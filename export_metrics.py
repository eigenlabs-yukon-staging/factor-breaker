"""Export only an authentic same-run accepted dossier, with full expression binding."""
from llm_verifier import pipeline
from llm_verifier.artifacts import verify_envelope
from llm_verifier.errors import VerifierError
from llm_verifier.files import clear_output,distinct_paths,read_json,write_json
from llm_verifier.jsonutil import canonical,digest
from expressions import accepted_bound,COARSE,ZERO,reviewed_context

def require(ok,message):
    if not ok:raise VerifierError('factoring_export_'+message)

def projection(record,expected_intake):
    data=verify_envelope(record,'dossier');phases=data['phases']
    require(type(phases) is list and len(phases) in (3,5),'phases')
    require(canonical(pipeline.dossier(*phases,finalized_at_ns=data['finalized_at_ns']))==canonical(record),'dossier_mismatch')
    require(not record['simulation'],'simulation_cannot_publish')
    intake=phases[0];require(intake['sha256']==expected_intake,'intake_mismatch')
    config=intake['data']['effective']['config'];objs=config['objectives']
    require(config['id']=='factor-breaker' and config['review_standard']=='factor-breaker-review-v1' and config['allow_unscored'],'review_contract')
    require(len(objs)==1 and objs[0]['name']=='exponential_rate' and objs[0]['direction']=='-' and objs[0]['score_source']=={'claim':0} and objs[0].get('score_minimum')==ZERO and objs[0].get('score_maximum')==ZERO,'objective_contract')
    result=dict(data['yukon_projection'])
    if not data['judgment']['valid']:return result
    manifest,files=intake['data']['manifest'],intake['data']['files']
    try:b=accepted_bound(manifest,files)
    except (ValueError,KeyError,TypeError) as ex:raise VerifierError('factoring_bound_contract') from ex
    if b is None:
        require(not data['score_records'] and data['judgment']['scores'] is None,'lemma_score');return result
    source=digest({'source':{'claim':0},'files':digest(files)})
    expected=[{'objective':'exponential_rate','source_sha256':source,'record':ZERO,'projection':'finite'}]
    require(canonical(data['score_records'])==canonical(expected) and data['judgment']['scores']==[0.0],'score_records')
    statement=manifest['claims'][0]['statement']
    evidence={f:files[f]['sha256'] for f in manifest['claims'][0]['evidence']}
    provenance={'statement':statement,'source_sha256':source,'evidence':evidence}
    binding={'intake_sha256':intake['sha256'],'dossier_sha256':record['sha256']}
    result['metrics']={
      'factoring_expression':{'version':'reviewed-expression-v1','expression':b['expression'],'context':reviewed_context(b),**provenance,**binding},
      'factoring_envelope':{'version':'factoring-envelopes-v1','comparator':'asymptotic-v1','scope':'integer-factorization-all-naturals-v1','model':'finite-alphabet-mathlib-tm2-v1','notation':'big-o',**binding,'resources':{'time':{'bound':b['envelope'] if b['envelope'] is not None else COARSE,**provenance}}},
      'factoring':{'version':'factoring-bound-v1','bound':b,'baseline':'PALOMAR-2026-10-28-000015-v1@5f5ff8f3823fa8fef8ee02a6f29049db3c76a0ce','status':'accepted_provisional','comparison':'Native ordering applies only to explicit envelopes; full expressions otherwise remain incomparable.','envelope_kind':'submitted_proved_envelope' if b['envelope'] is not None else 'coarse_consequence_only',**binding}
    }
    return result

def export(dossier_path,output,*,intake_path=None):
    require(intake_path is not None,'trusted_intake_required')
    distinct_paths([dossier_path,intake_path],[output]);clear_output(output)
    intake=read_json(intake_path);verify_envelope(intake,'intake')
    write_json(output,projection(read_json(dossier_path),intake['sha256']))
