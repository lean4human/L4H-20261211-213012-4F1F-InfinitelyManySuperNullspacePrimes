import Mathlib

def wishpool_target_prop : Prop :=
  let SquareMatrix (d : ℕ) := Matrix (Fin d) (Fin d) (ZMod 2)
  let closedNeighborhood (d : ℕ) (i j : Fin d) : Finset (Fin d × Fin d) :=
    Finset.univ.filter fun p =>
      (p.1 = i ∧ p.2 = j) ∨
      (p.2 = j ∧ (p.1.val + 1 = i.val ∨ i.val + 1 = p.1.val)) ∨
      (p.1 = i ∧ (p.2.val + 1 = j.val ∨ j.val + 1 = p.2.val))
  let isNullspace (d : ℕ) (A : SquareMatrix d) : Prop :=
    (∃ i j : Fin d, A i j ≠ 0) ∧
    ∀ i j : Fin d, Finset.sum (closedNeighborhood d i j) (fun p => A p.1 p.2) = 0
  let hasZeroLine (d : ℕ) (A : SquareMatrix d) : Prop :=
    (∃ i : Fin d, ∀ j : Fin d, A i j = 0) ∨
    (∃ j : Fin d, ∀ i : Fin d, A i j = 0)
  let isSuperNullspacePrime (n : ℕ) : Prop :=
    let d := n - 1
    1 ≤ n ∧
      (∃ A : SquareMatrix d, isNullspace d A) ∧
      ¬ (∃ A : SquareMatrix d, isNullspace d A ∧ hasZeroLine d A)
  Set.Infinite {n : ℕ | isSuperNullspacePrime n}
