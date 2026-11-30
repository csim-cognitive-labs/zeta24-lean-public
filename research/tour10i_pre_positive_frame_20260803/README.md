# Tour 10I-pre Positive Frame Experiment

Run:

```bash
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1
export NUMEXPR_NUM_THREADS=1
PYTHONPATH=. ./venv/bin/python research/tour10i_pre_positive_frame_20260803/run_terminal_positive_frame_experiment.py
```

Verdict: `D. POSITIVE_DEFECT_MATRIX_FAILS`.

The route is paused: the real finite scale-four defect matrix is not the historical positive diagonal defect once cross terms are retained.
