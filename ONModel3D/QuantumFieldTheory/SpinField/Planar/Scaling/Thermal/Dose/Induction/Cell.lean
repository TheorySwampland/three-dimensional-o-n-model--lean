module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Charge

/-! Signed predictions for individual residual thermal groups. The
tree and the radius are local to the remaining labels. Their estimates
are converted to a common diameter before merging the trees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction

open Critical QFTInfra.Foundation Cumulant Forest Finset MeasureTheory Prediction Stress.Fixed
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [Fintype I] [DecidableEq I] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {T : ℕ → ℝ} {M R K k m : ℕ} {a H U D C c B η : ℝ}
  {x : I → LatticeBond} {r : I → ℝ} {A : Finset I} {z : I}

theorem thermal_shell (hz : z ∈ A) (hk : 0 < k) (hb : 64 * (k : ℝ) ≤ B) :
    DependsOn (observe (x z).1 (corrected ν T M R K x A))
      (box (max 1 (radius B η x r A)) : Set Site) := by
  refine thermal_depends fun i hi => ?_
  by_cases h : k ≤ radius B η x r A
  · have h' := le_mul_of_one_le_left (gap_pos (x i) (x z)).le
      (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k from hk))
    exact h'.trans ((shell_large hk hb h hi hz).trans (Nat.cast_le.mpr (le_max_right ..)))
  have he : i = z := mem_singleton.mp (shell_single hk hb (lt_of_not_ge h) hz ▸ hi)
  rw [he]
  simp [gap]

theorem cell (hR : 0 < R) (ha : 0 ≤ a) (hc : 0 < c)
    (hC : 1 ≤ C) (hcH : c*H ≤ C) (hU : U ≤ C)
    (hl : Local ν T M R K k a H) (hu : Single ν T M R K a U)
    (hk : 0 < k) (hb : 64 * (k : ℝ) ≤ B) (hη : 0 < η)
    (hd : Diameter x D) (hm : 0 < m) (hi : Fintype.card I = m+1)
    (hr : Near D m x r) (hA : A.card ≤ K) (hz : z ∈ A) :
    let F := observe (x z).1 (corrected ν T M R K x A)
    let l := radius B η x r A
    ∃ t : Cumulant.Tree I, t.Fits A ∧
      (k ≤ l → c * prediction F l ≤ payment R a D (fee k η a C) x t A) ∧
      (l < k → ∀ σ, |F σ| ≤ payment R a D (fee k η a C) x t A) := by
  have hscale := half_scale hk hη (hd.half hm hi hr z)
  dsimp only
  by_cases hl' : k ≤ radius B η x r A
  · obtain ⟨t,ht,h⟩ := thermal_local hl hA hz hl' (x := x)
      (fun _ h₁ _ h₂ => shell_large hk hb hl' h₁ h₂)
    refine ⟨t,ht,fun _ => ?_,fun hlt => (hlt.not_ge hl').elim⟩
    refine pay hR hk hη ha (zero_le_one.trans hC) hd.pos
      (hscale.trans (scale_active hk hl' hz)) ht ?_
    refine (mul_le_mul_of_nonneg_left h hc.le).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (small_cost ht hC hcH) (Real.exp_pos _).le)
      (Real.exp_pos _).le
  · have hscale' := hscale.trans (scale_inactive hk (lt_of_not_ge hl') hz)
    obtain rfl := shell_single hk hb (lt_of_not_ge hl') hz
    let t : Cumulant.Tree I := ⟨z,id,fun _ => 0⟩
    have ht : t.Fits {z} := by simp [Tree.Fits,t]
    refine ⟨t,ht,fun h => (hl' h).elim,fun _ σ => ?_⟩
    refine pay hR hk hη ha (zero_le_one.trans hC) hd.pos hscale' ht ?_
    have hp : t.product R a x {z} = 1 := by simp [Tree.product,Tree.link,t]
    rw [hp,mul_one]
    exact (thermal_single hu x z _).trans
      (mul_le_mul_of_nonneg_right (small_cost ht hC hU) (Real.exp_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction
end
