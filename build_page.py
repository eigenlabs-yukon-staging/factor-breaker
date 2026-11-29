"""Build the deployment page once Yukon's actual identity and artwork URL are known."""
import argparse,json
from pathlib import Path

def page(benchmark_id,benchmark_ref,repository_url,artwork_url):
 rules=Path(__file__).with_name('rules.md').read_text()
 presentation={
  'version':1,'identity':{'slug':'factor-breaker','title':'Factor Breaker','category':'Mathematics','description':'Prove better deterministic integer-factorization time bounds. Every full asymptotic expression can be reviewed, including iterated-log savings. Fixed baseline: the paper’s 2^{o(n)} theorem.'},
  'artwork':{'src':artwork_url,'alt':'A composite integer branching into its prime factors'},
  'credits':{'status':'provided','text':'Baseline: Isaac Rudich and Louis-Martin Rousseau, Deterministic Factoring in Time N^{o(1)}, version 2610.00600v1.'},
  'rules':{'objective':'Improve the full proved worst-case deterministic running time for Nat.minFac on all natural inputs, in the paper’s finite-alphabet TM2 model. There is no alpha restriction or finish line.','submission':'Submit a complete proof and a precisely quantified bound.json declaration. Only submission/ is editable. State every assumption, constant dependence, definition and simulation overhead.','evaluation':'The pinned LLM verifier reviews correctness, uniformity, bit costs and comparisons. Protected export code binds each full expression to the accepted original claim and immutable review artifacts.','limitations':'LLM acceptance is provisional. The paper is an admitted literature baseline. The numeric projection is tied at zero; distinct full expressions remain visible but are not automatically ordered. Only supported explicit envelopes can be automatically compared.'},
  'problemFormulation':{'body':rules},
  'howItWorks':{'body':'The fixed baseline asserts one deterministic machine with time $2^{o(n)}$, where $n$ is binary input length. Submit a proof of any explicit subexponential rate or a rigorously stronger bound. The leaderboard retains the full expression and quantifiers. A bound such as $2^{O(n/\\log\\log n)}$ is eligible if proved; it does not follow merely from the baseline.\n\nThe “Proved envelope” column is a secondary comparison aid. Its default $O(2^n)$ is only a coarse consequence, not the paper’s rate. Distinct expression/definition pairs stay incomparable on the main frontier, including when their envelopes differ. This preserves progress outside the native grammar. The zero numeric exponential-rate projection is not a rank.'},
  'participation':{'benchmarkRef':benchmark_ref,'repositoryUrl':repository_url,'prerequisites':'Git, Python 3.11+, and the Yukon CLI. Use the pinned verifier revision recorded in the repository.','cloneCommand':'yukon clone '+benchmark_ref,'setupCommand':'python -m pip install git+https://github.com/Layr-Labs/llm-verifier.git@939a35dbb233c062ae514bd9abc62d3168eba1fc','runCommand':'python expressions.py --root . && llm-verifier preflight --root .','editScope':'Edit submission/ only; read rules.md and baseline.md first.','submitCommand':'yukon submit'},
  'results':{'kind':'pareto','metricName':'Exponential-rate projection','unit':'','direction':'-','precision':0,'description':'Full reviewed expressions are authoritative. All subexponential bounds have projection zero; this graph does not rank their progress.','progressDescription':'Distinct accepted full time bounds remain visible; unsupported comparisons stay unresolved.','objectives':[{'name':'exponential_rate','label':'Exponential-rate projection','direction':'-','unit':'','precision':0}]},
  'resultTabs':[{'id':'full-time','label':'Full time bounds','kind':'metrics-frontier','comparator':'asymptotic-v1','metricsPath':'factoring_envelope','metricsVersion':'factoring-envelopes-v1','scope':'integer-factorization-all-naturals-v1','model':'finite-alphabet-mathlib-tm2-v1','notation':'big-o','useForFrontier':True,'columns':[{'key':'time','label':'Proved envelope (may be coarse)','direction':'-'}],'expressionColumns':[{'key':'full_time','label':'Full proved time bound','metricsPath':'factoring_expression','metricsVersion':'reviewed-expression-v1'}]}],
  'links':{'help':repository_url,'terms':'/terms','privacy':'/privacy'}
 }
 return {'benchmarkId':benchmark_id,'published':False,'presentation':presentation}
if __name__=='__main__':
 a=argparse.ArgumentParser()
 for f in ('benchmark-id','benchmark-ref','repository-url','artwork-url'):a.add_argument('--'+f,required=True)
 v=a.parse_args();print(json.dumps(page(v.benchmark_id,v.benchmark_ref,v.repository_url,v.artwork_url),indent=2))
