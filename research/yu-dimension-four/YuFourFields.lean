import YuFourSigns
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

namespace YuFour

open Matrix

theorem cast_three_permanent {F : Type*} [Field F] (a : Matrix (Fin 3) (Fin 3) ℤ) :
    ((a.map (Int.castRingHom F)).permanent) = (a.permanent : F) := by
  rw [permanent_three, permanent_three]
  simp [tripleProduct]

theorem sign_inverse_minor {F : Type*} [Field F] (two_ne : (2 : F) ≠ 0)
    (mask : Fin 512) (nonzero : ((signed mask).map (Int.castRingHom F)).det ≠ 0) :
    ∃ i j : Fin 4,
      let a := (signed mask).map (Int.castRingHom F)
      (a⁻¹.submatrix i.succAbove j.succAbove).permanent ≠ 0 := by
  let a := (signed mask).map (Int.castRingHom F)
  have hdet : (signed mask).det ≠ 0 := by
    intro h
    apply nonzero
    change ((Int.castRingHom F).mapMatrix (signed mask)).det = 0
    rw [← RingHom.map_det, h, map_zero]
  obtain ⟨i, j, hj⟩ := signed_adjugate_has_minor mask hdet
  refine ⟨i, j, ?_⟩
  change (a⁻¹.submatrix i.succAbove j.succAbove).permanent ≠ 0
  have hu : IsUnit a.det := isUnit_iff_ne_zero.mpr nonzero
  rw [a.nonsing_inv_apply hu]
  change (((↑hu.unit⁻¹ : F) • (a.adjugate.submatrix i.succAbove j.succAbove)).permanent) ≠ 0
  rw [Matrix.permanent_smul]
  apply mul_ne_zero (pow_ne_zero _ (Units.ne_zero _))
  have hmap : a.adjugate.submatrix i.succAbove j.succAbove =
      (((signed mask).adjugate.submatrix i.succAbove j.succAbove).map (Int.castRingHom F)) := by
    change (((Int.castRingHom F).mapMatrix (signed mask)).adjugate).submatrix _ _ = _
    rw [← RingHom.map_adjugate]
    rfl
  rw [hmap, cast_three_permanent]
  dsimp only at hj
  have h64 : (64 : F) ≠ 0 := by
    rw [show (64 : F) = 2^6 by norm_num]
    exact pow_ne_zero _ two_ne
  have h128 : (128 : F) ≠ 0 := by
    rw [show (128 : F) = 2^7 by norm_num]
    exact pow_ne_zero _ two_ne
  rcases hj with hv | hv | hv | hv
  · simpa [hv] using h64
  · simpa [hv] using neg_ne_zero.mpr h64
  · simpa [hv] using h128
  · simpa [hv] using neg_ne_zero.mpr h128

#print axioms sign_inverse_minor

end YuFour
