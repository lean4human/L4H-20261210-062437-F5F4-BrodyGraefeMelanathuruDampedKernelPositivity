-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Quantum.Decoherence.DampedSpinKernelPositivityRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Quantum.Decoherence.DampedSpinKernelPositivityRefutation.result
  intro n hn σ _hσ γ hγ t ht
  exact h n hn σ γ hγ t ht
