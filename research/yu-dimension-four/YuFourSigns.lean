import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace YuFour

open Matrix Equiv

def tripleProduct {R : Type*} [CommRing R] (a : Matrix (Fin 3) (Fin 3) R) : R :=
  a 0 0 * (a 1 1 * a 2 2 + a 1 2 * a 2 1) +
    a 0 1 * (a 1 0 * a 2 2 + a 1 2 * a 2 0) +
    a 0 2 * (a 1 0 * a 2 1 + a 1 1 * a 2 0)

theorem permanent_three {R : Type*} [CommRing R] (a : Matrix (Fin 3) (Fin 3) R) :
    a.permanent = tripleProduct a := by
  have perms : (Finset.univ : Finset (Perm (Fin 3))) =
      {1, swap 0 1, swap 0 2, swap 1 2, swap 0 1 * swap 0 2, swap 0 2 * swap 0 1} := by
    decide
  unfold Matrix.permanent tripleProduct
  rw [perms]
  simp (disch := decide) [Finset.sum_insert, Fin.prod_univ_three, Perm.mul_apply, swap_apply_def]
  ring

def signed (mask : Fin 512) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => if i = 0 ∨ j = 0 then 1 else
    if mask.val.testBit (3 * (i.val - 1) + (j.val - 1)) then -1 else 1

def cofactor (a : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => (-1) ^ (j.val + i.val) *
    ((a.submatrix j.succAbove i.succAbove).det)

theorem cofactor_eq_adjugate (a : Matrix (Fin 4) (Fin 4) ℤ) : cofactor a = a.adjugate := by
  ext i j
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  rfl

def detThreeInt (a : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  a 0 0 * (a 1 1 * a 2 2 - a 1 2 * a 2 1) -
    a 0 1 * (a 1 0 * a 2 2 - a 1 2 * a 2 0) +
    a 0 2 * (a 1 0 * a 2 1 - a 1 1 * a 2 0)

theorem detThreeInt_eq (a : Matrix (Fin 3) (Fin 3) ℤ) :
    detThreeInt a = a.det := by
  rw [Matrix.det_fin_three]
  unfold detThreeInt
  ring

def fastCofactor (a : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => (-1) ^ (j.val + i.val) * detThreeInt (a.submatrix j.succAbove i.succAbove)

def fastDet (a : Matrix (Fin 4) (Fin 4) ℤ) : ℤ :=
  a 0 0 * fastCofactor a 0 0 + a 0 1 * fastCofactor a 1 0 +
    a 0 2 * fastCofactor a 2 0 + a 0 3 * fastCofactor a 3 0

theorem fastCofactor_eq (a : Matrix (Fin 4) (Fin 4) ℤ) : fastCofactor a = a.adjugate := by
  rw [← cofactor_eq_adjugate]
  ext i j
  simp [fastCofactor, cofactor, detThreeInt_eq]

theorem fastDet_eq (a : Matrix (Fin 4) (Fin 4) ℤ) : fastDet a = a.det := by
  simpa only [fastDet, fastCofactor_eq, Fin.sum_univ_four] using
    (Matrix.det_eq_sum_mul_adjugate_row a 0).symm

abbrev goodMinor (a : Matrix (Fin 4) (Fin 4) ℤ) (i j : Fin 4) : Prop :=
  let value := tripleProduct ((fastCofactor a).submatrix i.succAbove j.succAbove)
  value = 64 ∨ value = -64 ∨ value = 128 ∨ value = -128

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem signed_blocks_check :
    ∀ high : Fin 16, ∀ tail : Fin 32,
      let a := signed ⟨32 * high.val + tail.val, by omega⟩
      fastDet a = 0 ∨ ∃ i j, goodMinor a i j := by
  intro high
  fin_cases high <;> decide +kernel

theorem signed_adjugate_has_minor (mask : Fin 512) (h : (signed mask).det ≠ 0) :
    ∃ i j : Fin 4,
      let value := ((signed mask).adjugate.submatrix i.succAbove j.succAbove).permanent
      value = 64 ∨ value = -64 ∨ value = 128 ∨ value = -128 := by
  let high : Fin 16 := ⟨mask.val / 32, by omega⟩
  let tail : Fin 32 := ⟨mask.val % 32, Nat.mod_lt _ (by decide)⟩
  have idx : (⟨32 * high.val + tail.val, by omega⟩ : Fin 512) = mask := by
    apply Fin.ext
    change 32 * (mask.val / 32) + mask.val % 32 = mask.val
    omega
  have outcome := signed_blocks_check high tail
  dsimp only at outcome
  rw [idx, fastDet_eq] at outcome
  rcases outcome.resolve_left h with ⟨i,j,hij⟩
  exact ⟨i, j, by simpa [goodMinor, fastCofactor_eq, permanent_three] using hij⟩

def permanentalCofactors (a : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => tripleProduct (a.submatrix i.succAbove j.succAbove)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem signed_cofactors_blocks_check :
    ∀ high : Fin 16, ∀ tail : Fin 32,
      let a := signed ⟨32 * high.val + tail.val, by omega⟩
      let c := fastDet (permanentalCofactors (fastCofactor a))
      fastDet a = 0 ∨ c = 2^27 ∨ c = -(2^27) ∨ c = 2^32 ∨ c = -(2^32) := by
  intro high
  fin_cases high <;> decide +kernel

theorem signed_cofactor_det (mask : Fin 512) (h : (signed mask).det ≠ 0) :
    let c := (permanentalCofactors (signed mask).adjugate).det
    c = 2^27 ∨ c = -(2^27) ∨ c = 2^32 ∨ c = -(2^32) := by
  let high : Fin 16 := ⟨mask.val / 32, by omega⟩
  let tail : Fin 32 := ⟨mask.val % 32, Nat.mod_lt _ (by decide)⟩
  have idx : (⟨32 * high.val + tail.val, by omega⟩ : Fin 512) = mask := by
    apply Fin.ext
    change 32 * (mask.val / 32) + mask.val % 32 = mask.val
    omega
  have outcome := signed_cofactors_blocks_check high tail
  dsimp only at outcome
  rw [idx, fastDet_eq] at outcome
  simpa only [fastDet_eq, fastCofactor_eq] using outcome.resolve_left h

#print axioms YuFour.signed_adjugate_has_minor
#print axioms YuFour.signed_cofactor_det

end YuFour
