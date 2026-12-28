module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Variable

/-! Use the same four-arm exponent uniformly over the moving windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Classical Construction.WallGate
variable {σ C K P : ℝ} {t u L n : ℕ}

theorem strict_power_all (h : Thin.PowerOne σ C K) (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (ht : 1 ≤ t) (hL : 64 * (64 * t) ≤ L) (hfar : 1024 * K * t ≤ L) :
    Angle.UniformCross (window u L) (firstAt u (64 * t) L) (last u L)
      ((C * (1024 : ℝ) ^ σ) * ((t : ℝ) / L) ^ σ) := by
  have h₁ : (L : ℝ) ≤ 8 * ((L / 4 : ℕ) : ℝ) :=
    by exact_mod_cast (by omega : L ≤ 8 * (L / 4))
  have h₂ : K * ((2 * (64 * t) : ℕ) : ℝ) ≤ ((L / 4 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h₃ : ∀ x ∈ firstAt u (64 * t) L, ‖x - (0 : Site)‖ ≤ ((2 * (64 * t) : ℕ) : ℝ) :=
    fun _ hx => by rw [sub_zero]; exact Critical.mem_box_norm.mp (Finset.mem_inter.mp hx).2
  have h₄ : ∀ x ∈ last u L, ((L / 4 : ℕ) : ℝ) ≤ ‖x - (0 : Site)‖ := by
    intro x hx
    rw [sub_zero]
    have hn := (Finset.mem_sdiff.mp hx).2
    refine (Nat.cast_le.mpr (by omega : L / 4 ≤ L / 2 - 1)).trans ?_
    exact (lt_of_not_ge fun h' => hn (Critical.mem_box_norm.mpr h')).le
  refine (h _ _ (by omega) h₂ 0 _ _ _ h₃ h₄).mono ?_
  rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1024) (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hσ) hC
  have hl : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hr : 0 < ((L / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L / 4)
  rw [← mul_div_assoc, div_le_div_iff₀ hr hl]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg t)]

private theorem short_bound_all (hσ : 0 ≤ σ)
    (ht : 1 ≤ t) (hL : 64 * (64 * t) ≤ L) (hs : (L : ℝ) < 1024 * K * t) :
    (∑ ω : BondState (window u L) with Bad (64 * t) L ω, weight (punctured t n) ω) ≤ (max (1024 * K) 1) ^ σ * ((t : ℝ) / L) ^ σ := by
  have hK : 0 < max (1024 * K) 1 := zero_lt_one.trans_le (le_max_right _ _)
  rw [← Real.mul_rpow hK.le (by positivity), ← mul_div_assoc]
  refine (show (∑ ω : BondState (window u L) with Bad (64 * t) L ω,
      weight (punctured t n) ω) ≤ 1 from
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ω _ _ => weight_nonneg _ ω)).trans_eq (total _ _)).trans (Real.one_le_rpow ?_ hσ)
  rw [le_div_iff₀ (by exact_mod_cast (show 0 < L by omega) : 0 < (L : ℝ)), one_mul]
  exact hs.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem boundAll (hp : Thin.PowerOne σ C K) (hσ : 1 / 2 < σ) (hC : 0 ≤ C)
    (hj : JointAll) (htail : CollarTailAll P) (hP : 0 ≤ P) : BoundAll (σ * 4) := by
  let D := C * (1024 : ℝ) ^ σ
  let U := (max (1024 * K) 1) ^ (σ * 4)
  let V := 2 * P * (2 * D) ^ 4
  have hU : 0 < U := Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_right _ _)) _
  refine ⟨max U V, hU.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [eventually_ge_atTop 1, hj, htail] with t ht hj' htail' u h₁ h₂ L hL n hn
  by_cases hfar : 1024 * K * t ≤ L
  · have hr := strict_power_all (u := u) hp (by linarith) hC ht hL hfar
    have hb := (hj' u h₁ h₂ L hL n hn _ (by positivity) hr).of_tail
      (htail' u h₁ h₂ L hL n hn) hP (by omega) hL
    refine hb.trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (le_max_right U V)
        (by positivity : 0 ≤ ((t : ℝ) / L) ^ (σ * 4))))
    have he : ((t : ℝ) / L) ^ (σ * 4) = (((t : ℝ) / L) ^ σ) ^ 4 := by
      simpa using Real.rpow_mul_natCast (by positivity : 0 ≤ (t : ℝ) / L) σ 4
    rw [he]
    dsimp only [V, D]
    ring
  · exact (short_bound_all (u := u) (n := n) (σ := σ * 4) (by linarith) ht hL (not_le.mp hfar)).trans
      (mul_le_mul_of_nonneg_right (le_max_left U V) (by positivity))

theorem exists_boundAll (hp : Thin.PowerOne σ C K) (hσ : 1 / 2 < σ) (hC : 0 ≤ C)
    (hj : JointAll) (htail : CollarTailAll P) (hP : 0 ≤ P) :
    ∃ a : ℝ, 2 < a ∧ BoundAll a :=
  ⟨σ * 4, by linarith, boundAll hp hσ hC hj htail hP⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
