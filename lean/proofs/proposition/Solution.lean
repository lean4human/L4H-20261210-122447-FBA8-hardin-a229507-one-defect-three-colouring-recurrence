-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA229507Strip

private theorem hardinA229507_count_eq (n : ℕ) :
    A229507.count n = D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA229507Strip.a n := by
  with_unfolding_all rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  simpa only [hardinA229507_count_eq] using
    D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA229507Strip.result t
