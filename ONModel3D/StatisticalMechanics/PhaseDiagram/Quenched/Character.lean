module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.BlockGreen

/-! The cube multiplier estimate in continuity/quenched.md, line 65.
A cube site is reached by at most one side length of unit steps in
each coordinate. The dispersion controls the character on each step. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open StatMech.FrontierA

variable {r k : ℕ} {x : Site}

private theorem norm_character_sum {I : Type} [Fintype I] (χ : Periodic.Frequency k)
    (v : I → DyadicTorus k) :
    ‖χ (∑ i, v i) - 1‖ ≤ ∑ i, ‖χ (v i) - 1‖ := by
  refine Finset.le_sum_of_subadditive (fun y => ‖χ y - 1‖) ?_ ?_ Finset.univ v
  · simp [AddChar.map_zero_eq_one]
  · intro a b
    rw [AddChar.map_add_eq_mul, show χ a * χ b - 1 = (χ a - 1) * χ b + (χ b - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, AddChar.norm_apply, mul_one]

private theorem norm_character_step (χ : Periodic.Frequency k) (i : Fin 3) :
    ‖χ (isingTorusStep i) - 1‖ ≤ Real.sqrt (isingTorusCharacterDispersion χ) := by
  apply Real.le_sqrt_of_sq_le
  rw [norm_sub_rev, ← Complex.normSq_eq_norm_sq]
  exact Finset.single_le_sum (f := fun j => Complex.normSq (1 - χ (isingTorusStep j)))
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

theorem norm_character_sub_one_le (hx : x ∈ Periodic.cube r) (χ : Periodic.Frequency k) :
    ‖χ (dyadicProjection k x) - 1‖ ≤
      3 * (isingDyadicSide r : ℝ) * Real.sqrt (isingTorusCharacterDispersion χ) := by
  have hi (i : Fin 3) : 0 ≤ x i ∧ x i < (isingDyadicSide r : ℤ) :=
    Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx i)
  have he : dyadicProjection k x =
      ∑ i : Fin 3, ∑ _ : Fin (x i).toNat, isingTorusStep (k := k) i := by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : Pi.single i (x i) = (x i).toNat • (Pi.single i 1 : Site) := by
      rw [← Pi.single_smul, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg (hi i).1]
    rw [hs, map_nsmul, dyadicProjection_step, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rfl
  rw [he]
  refine (norm_character_sum χ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, (isingDyadicSide r : ℝ) * Real.sqrt (isingTorusCharacterDispersion χ) := by
      refine Finset.sum_le_sum fun i _ => (norm_character_sum χ
        (fun _ : Fin (x i).toNat => isingTorusStep i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hle : (x i).toNat ≤ isingDyadicSide r := by have := hi i; omega
      exact mul_le_mul (Nat.cast_le.mpr hle) (norm_character_step χ i)
        (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem norm_character_neg_sub_one_le (hx : x ∈ Periodic.cube r) (χ : Periodic.Frequency k) :
    ‖χ (-(dyadicProjection k x)) - 1‖ ≤
      3 * (isingDyadicSide r : ℝ) * Real.sqrt (isingTorusCharacterDispersion χ) := by
  rw [AddChar.map_neg_eq_conj, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]
  exact norm_character_sub_one_le hx χ

theorem norm_character_projection_neg_sub_one_le (hx : x ∈ Periodic.cube r)
    (χ : Periodic.Frequency k) :
    ‖χ (dyadicProjection k (-x)) - 1‖ ≤
      3 * (isingDyadicSide r : ℝ) * Real.sqrt (isingTorusCharacterDispersion χ) := by
  rw [map_neg]
  exact norm_character_neg_sub_one_le hx χ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
