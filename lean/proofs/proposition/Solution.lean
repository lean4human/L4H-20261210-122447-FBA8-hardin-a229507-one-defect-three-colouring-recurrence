-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA229507Strip

open D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects
open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.Combinatorics.TraceAvoidingArrays

private theorem hardinA229507_defects_eq {q k : ℕ}
    (H V : Finset (Fin k × Fin k)) (rows : List (A229507.Row q k)) :
    A229507.defects H V rows = DefectTransfer.defects H V rows := by
  have tail_eq (r : A229507.Row q k) (rs : List (A229507.Row q k)) :
      A229507.tailDefects H V r rs = DefectTransfer.tailDefects H V r rs := by
    induction rs generalizing r with
    | nil => rfl
    | cons t ts ih =>
        simp only [A229507.tailDefects, DefectTransfer.tailDefects,
          A229507.bondDefects, DefectTransfer.bondDefects, ih]
  cases rows with
  | nil => rfl
  | cons r rs =>
      simp only [A229507.defects, DefectTransfer.defects,
        A229507.bondDefects, DefectTransfer.bondDefects, tail_eq]

private theorem hardinA229507_count_eq (n : ℕ) :
    A229507.count n = D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA229507Strip.a n := by
  unfold A229507.count HardinA229507Strip.a
  -- The two filters carry different decidability instances. `congr` reduces the
  -- equality to the two predicates and closes the instance goal by subsingletons.
  congr 2
  simp only [hardinA229507_defects_eq,
    A229507.horizontal, HardinA203980StripData.horizontal,
    A229507.between, HardinA203980StripData.between,
    A229507.Canonical, HardinA233177Canonical.Canonical]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  simpa only [hardinA229507_count_eq] using
    D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA229507Strip.result t
