"""Protected declaration contract. Parsing never establishes a mathematical claim."""
import argparse,json,re
from fractions import Fraction
from pathlib import Path

VERSION='factoring-bound-v1'
ZERO={'numerator':'0','denominator':'1'}
COARSE={'coefficient':'1','exponent':[{'coefficient':'1','nPower':'1','logPower':'0'}],'nPower':'0','logPower':'0'}
CONTEXT='One uniform finite-alphabet Mathlib TM2 machine computes Nat.minFac on every natural input; n = length(Computability.encodeNat N).'
BASE_DEFINITIONS='T_M(n) is the worst-case step bound in the fixed TM2 model. The same M works for all k. Constants C_k do not depend on input N or length n.'
BASE_GUARANTEE='There exists one machine M such that for every integer k >= 1 there is an integer C_k >= 1 with T_M(n) <= C_k * 2^{floor(n/k)} for every n >= 0.'

def require(ok,message):
    if not ok: raise ValueError(message)

def text(v,maximum):
    require(type(v) is str and v.strip() and len(v.encode('utf-16-le'))//2<=maximum and all(ord(c)>=32 or c in '\n\t' for c in v),'invalid text')

def rational(v):
    require(type(v) is str and len(v)<=256 and re.fullmatch(r'-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?',v) is not None,'invalid rational')
    x=Fraction(v);require(str(x)==v,'noncanonical rational');return x

def envelope(e):
    require(type(e) is dict and set(e)=={'coefficient','exponent','nPower','logPower'},'invalid envelope fields')
    require(rational(e['coefficient'])>0,'positive coefficient required')
    rational(e['nPower']);rational(e['logPower'])
    require(type(e['exponent']) is list and len(e['exponent'])<=64,'invalid exponent')
    groups={}
    outer=rational(e['nPower'])
    for t in e['exponent']:
        require(type(t) is dict and set(t)=={'coefficient','nPower','logPower'},'invalid exponent term')
        for v in t.values():rational(v)
        power,logpower=rational(t['nPower']),rational(t['logPower'])
        require(power>0 or (power==0 and logpower>0),'unsupported exponent growth domain')
        a=rational(t['coefficient'])
        if power==0 and logpower==1:outer+=a
        else:groups[(power,logpower)]=groups.get((power,logpower),Fraction(0))+a
    for a in [outer,*groups.values()]:
        require(len(str(abs(a.numerator)))<=256 and len(str(a.denominator))<=256,'normalized rational too large')

def reviewed_context(b):
    return b['context']+' Quantified guarantee: '+b['guarantee']+' Definitions: '+b['definitions']

def validate(b):
    require(type(b) is dict and set(b)=={'version','kind','expression','context','guarantee','definitions','envelope'},'invalid declaration fields')
    require(b['version']==VERSION and b['kind'] in ('baseline','quantified'),'invalid version or kind')
    for field,limit in [('expression',2048),('context',4000),('guarantee',8000),('definitions',8000)]:text(b[field],limit)
    require(b['context']==CONTEXT,'fixed scope/model mismatch')
    text(reviewed_context(b),4000)
    if b['kind']=='baseline':
        require(b['expression']==r'2^{o(n)}' and b['guarantee']==BASE_GUARANTEE and b['definitions']==BASE_DEFINITIONS and b['envelope'] is None,'baseline is fixed')
    if b['envelope'] is not None:envelope(b['envelope'])
    return b

def statement(b):
    validate(b)
    e=b['envelope']
    result=(b['context']+' Full time expression: '+b['expression']+'. Quantified guarantee: '+b['guarantee']+' Definitions: '+b['definitions']+
      ' This same machine has limsup as n tends to infinity of log2(max(2,T_M(n)))/n equal to zero. It also has the coarse upper bound T_M(n)=O(2^n).')
    if e is not None:
        result+=' Additionally, T_M(n)=O(E(n)), with E(n)=c*2^{sum_i a_i*n^{p_i}*(log2 n)^{q_i}}*n^b*(log2 n)^d and exact parameters '+json.dumps(e,sort_keys=True,separators=(',',':'))+'. Here c is coefficient, a_i,p_i,q_i are the exponent terms, and b,d are nPower,logPower. All thresholds and constants are independent of n and N.'
    require(len(result)<=32768,'claim too long');return result

def claim(b,evidence):
    require(type(evidence) is list and evidence==sorted(set(evidence)) and {'bound.json','proof.md'}<=set(evidence),'invalid evidence')
    return {'statement':statement(b),'score':ZERO,'evidence':evidence}

def accepted_bound(manifest,files):
    claims=manifest['claims']
    if all(type(c) is str for c in claims):return None
    require(claims and type(claims[0]) is dict and all(type(c) is str for c in claims[1:]),'main claim must be claim 0')
    require('bound.json' in files,'missing bound.json')
    # Verifier's JSON reader already rejects duplicate keys and nonfinite values.
    from llm_verifier.jsonutil import loads,canonical
    b=loads(files['bound.json']['text'].encode());validate(b)
    evidence=claims[0]['evidence'];require(all(f in files for f in evidence),'missing evidence')
    require(canonical(claims[0])==canonical(claim(b,evidence)),'claim/declaration mismatch')
    return b

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--root',default='.');args=ap.parse_args();p=Path(args.root)/'submission'
    b=json.loads((p/'bound.json').read_text());ev=sorted(x.relative_to(p).as_posix() for x in p.rglob('*') if x.is_file() and x.name!='submission.json')
    j={'version':1,'title':'Fixed baseline: deterministic factoring in 2^{o(n)}' if b['kind']=='baseline' else 'Deterministic factoring: '+b['expression'],'claims':[claim(b,ev)],'experiments':[]}
    (p/'submission.json').write_text(json.dumps(j,indent=2)+'\n')
