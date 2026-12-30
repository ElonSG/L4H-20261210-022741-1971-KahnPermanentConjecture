import YuFourFields

namespace YuFour

open Matrix Equiv

theorem permanent_expand_first {F : Type*} [Field F] {n : ℕ}
    (a : Matrix (Fin (n+1)) (Fin (n+1)) F) :
    a.permanent = ∑ i : Fin (n+1), a i 0 * (a.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.prod_univ_succ, Matrix.permanent, Matrix.submatrix, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.swap_self, Equiv.coe_refl, id, Fin.succAbove_zero, Matrix.of_apply]
  · rw [← Matrix.permanent_permute_cols i.cycleRange, Matrix.permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, Matrix.submatrix, Matrix.of_apply, id,
      Fin.succAbove_cycleRange]

def completionPick (j k : Fin 4) : Fin 4 ↪ Fin 4 ⊕ Fin 4 :=
  ⟨Fin.cases (Sum.inr k) fun v => Sum.inl (j.succAbove v), by
    intro i l
    refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) l <;> intro h
    · rfl
    · cases h
    · cases h
    · have eq : j.succAbove x = j.succAbove y := Sum.inl.inj h
      rw [Fin.succAbove_right_injective eq]⟩

@[simp] theorem completionPick_zero (j k : Fin 4) : completionPick j k 0 = Sum.inr k := rfl

@[simp] theorem completionPick_succ (j k : Fin 4) (s : Fin 3) :
    completionPick j k s.succ = Sum.inl (j.succAbove s) := rfl

theorem three_plus_one {F : Type*} [Field F] (a b : Matrix (Fin 4) (Fin 4) F)
    (hb : b.det ≠ 0) (i j : Fin 4)
    (hminor : (a.submatrix i.succAbove j.succAbove).permanent ≠ 0) :
    ∃ k : Fin 4, (Matrix.submatrix (fun i => Sum.elim (a i) (b i))
      id (completionPick j k)).permanent ≠ 0 := by
  let r (q : Fin 4) := (a.submatrix q.succAbove j.succAbove).permanent
  by_contra! vanishes
  have hvec : r ᵥ* b = 0 := by
    funext k
    have eq := vanishes k
    rw [permanent_expand_first] at eq
    simpa [Matrix.vecMul, dotProduct, Matrix.submatrix, r, mul_comm] using eq
  have hz : r = 0 := by
    calc
      r = r ᵥ* (b * b⁻¹) := by rw [b.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hb), vecMul_one]
      _ = 0 := by rw [← vecMul_vecMul, hvec, zero_vecMul]
  exact hminor (congrFun hz i)

def counterA : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 1, 1, 1; 1, 0, 0, -1; 1, 0, -1, 0; 1, -1, 0, 0]

def counterB : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 1, 1, 1; -1, 0, 0, 1; -1, 0, 1, 0; -1, 1, 0, 0]

def fourCols (i j k l : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun r c => (![counterA r i, counterA r j, counterB r k, counterB r l] : Fin 4 → ℤ) c

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem balanced_counterexample :
    fastDet counterA = 2 ∧ fastDet counterB = -2 ∧
    (∀ i j k l : Fin 4, i < j → k < l → (fourCols i j k l).permanent = 0) := by
  refine ⟨by decide, by decide, ?_⟩
  intro i
  fin_cases i <;> decide +kernel

theorem counterexample_completion :
    (Matrix.submatrix (fun i => Sum.elim (counterA i) (counterB i))
      id (completionPick 0 0)).permanent = -2 := by
  decide +kernel

#print axioms permanent_expand_first
#print axioms three_plus_one
#print axioms balanced_counterexample
#print axioms counterexample_completion

end YuFour
