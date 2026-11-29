import copy,json,unittest
from pathlib import Path
from expressions import validate,claim,accepted_bound,COARSE
class DeclarationTests(unittest.TestCase):
 def setUp(self):self.b=json.loads(Path('submission/bound.json').read_text())
 def test_fixed_baseline(self):validate(self.b)
 def test_baseline_cannot_be_changed(self):
  self.b['guarantee']='A different theorem'
  with self.assertRaises(ValueError):validate(self.b)
 def test_arbitrary_iterated_log(self):
  self.b.update(kind='quantified',expression=r'2^{O(n/\log\log\log n)}',guarantee='There exist C,n0 such that T(n)<=C*2^{C*n/log2(log2(log2(n)))} for n>=n0.',definitions='n0>=16; all constants independent of n and N.')
  validate(self.b)
 def test_constant_exponent_monomial_rejected(self):
  self.b.update(kind='quantified',envelope=copy.deepcopy(COARSE));self.b['envelope']['exponent'].append({'coefficient':'1','nPower':'0','logPower':'0'})
  with self.assertRaises(ValueError):validate(self.b)
 def test_raw_text_limit(self):
  self.b.update(kind='quantified',expression=' '*2048+'x')
  with self.assertRaises(ValueError):validate(self.b)
 def test_astral_text_limit(self):
  self.b.update(kind='quantified',expression='𝑛'*1025)
  with self.assertRaises(ValueError):validate(self.b)
 def test_fixed_model(self):
  self.b['context']='Unit cost oracle'
  with self.assertRaises(ValueError):validate(self.b)
 def test_source_claim_binding(self):
  m={'claims':[claim(self.b,['bound.json','proof.md'])]};files={'bound.json':{'text':json.dumps(self.b)},'proof.md':{'text':'test'}}
  self.assertEqual(accepted_bound(m,files),self.b)
  m['claims'][0]['statement']+=' Tampered'
  with self.assertRaises(ValueError):accepted_bound(m,files)
if __name__=='__main__':unittest.main()
