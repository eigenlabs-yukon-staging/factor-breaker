"""Local benchmark adapter. Hosted runs use the pinned workflow and trusted exporter."""
import subprocess,sys
from export_metrics import export
subprocess.run([sys.executable,'-m','llm_verifier','finalize','--intake','.yukon/work/intake.json','--initial','.yukon/work/initial.json','--initial-review','.yukon/work/review.json','--score','.yukon/raw-score.json','--dossier','.yukon/dossier.json'],check=True)
export('.yukon/dossier.json','.yukon/score.json',intake_path='.yukon/work/intake.json')
