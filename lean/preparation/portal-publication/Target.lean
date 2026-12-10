import Mathlib

abbrev A229507.Row (q k : ℕ) := Fin k → Fin q

def A229507.horizontal : Finset (Fin 5 × Fin 5) := ∅

/-- Column pairs for diagonal and antidiagonal bonds between consecutive rows. -/
def A229507.between : Finset (Fin 5 × Fin 5) :=
  {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3)}

def A229507.bondDefects {q k : ℕ} (E : Finset (Fin k × Fin k))
    (r t : A229507.Row q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def A229507.tailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    A229507.Row q k → List (A229507.Row q k) → ℕ
  | _, [] => 0
  | r, t :: ts => A229507.bondDefects V r t + A229507.bondDefects H t t +
      A229507.tailDefects H V t ts

def A229507.defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (A229507.Row q k) → ℕ
  | [] => 0
  | r :: rs => A229507.bondDefects H r r + A229507.tailDefects H V r rs

def A229507.Canonical {C : Type*} [LT C] {k : ℕ} (P : C → Fin k) : Prop :=
  ∀ i b, b < P i → ∃ j, j < i ∧ P j = b

/-- Count the arrays with exactly one monochromatic bond and row-major colour introduction. -/
def A229507.count (n : ℕ) : ℕ :=
  letI : DecidablePred (fun f : Fin n × Fin 5 → Fin 3 =>
    @A229507.Canonical (Fin n × Fin 5)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 f) :=
    fun _ => by unfold A229507.Canonical; infer_instance
  (Finset.univ.filter fun f : Fin n × Fin 5 → Fin 3 =>
    A229507.defects A229507.horizontal A229507.between (List.ofFn fun i j => f (i, j)) = 1 ∧
    (@A229507.Canonical (Fin n × Fin 5)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 f)).card

/-- The recurrence at index t + 10 covers all integer indices n ≥ 10. -/
def wishpool_target_prop : Prop :=
  ∀ t : ℕ,
    (A229507.count (t + 10) : ℤ) =
      30 * A229507.count (t + 9) - 225 * A229507.count (t + 8) -
        540 * A229507.count (t + 7) + 8748 * A229507.count (t + 6) -
        9720 * A229507.count (t + 5) - 72900 * A229507.count (t + 4) +
        174960 * A229507.count (t + 3) - 104976 * A229507.count (t + 2)
