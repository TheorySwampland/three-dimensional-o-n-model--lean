module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Project.Line

/-! Only the two terms with one vacuum leg survive the normalized
two-copy flow. The expansion holds on the entire closed alternating
subspace before the scale tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Double

open Filter
open scoped Topology InnerProductSpace TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {X : Type*} {l : Filter X} {N : Submodule ℝ H}

private theorem wedge_scale_add (x y z : H) (a : ℝ) :
    wedge (x + a • y) z = wedge x z + a • wedge y z := by
  have flip (u : H) : wedge u z = -bundle z u := by
    rw [bundle_apply,wedge,wedge,← smul_neg,neg_sub]
  rw [flip,map_add,map_smul,flip,flip]
  module

private theorem collapse (Ω x y : H) : wedge (line Ω x) (line Ω y) = 0 := by
  rw [line_apply,line_apply,wedge,simple,simple,TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul',TensorProduct.tmul_smul,← TensorProduct.smul_tmul',
    smul_comm ⟪Ω,x⟫_ℝ,sub_self,smul_zero]

private theorem cross_terms (L R : H →L[ℝ] H) (x y : H) :
    both L R (wedge x y) + both R L (wedge x y) =
      wedge (L x) (R y) + wedge (R x) (L y) := by
  simp only [wedge,map_smul,map_sub,both_simple]
  module

private theorem expand (Ω : H) (D R : H →L[ℝ] H) {a : ℝ} (ha : 0 < a)
    (hd : ∀ x ∈ N, D x = line Ω x + a • R x) {v : Space H} (hv : v ∈ skew N) :
    a⁻¹ • both D D v =
      both (line Ω) R v + both R (line Ω) v + a • both R R v := by
  rw [inv_smul_eq_iff₀ ha.ne']
  refine ContinuousLinearMap.eqOn_closure_span (f := both D D)
    (g := a • (both (line Ω) R + both R (line Ω) + a • both R R))
    (s := {u : Space H | ∃ x ∈ N, ∃ y ∈ N, wedge x y = u}) ?_ hv
  rintro _ ⟨x,hx,y,hy,rfl⟩
  change both D D (wedge x y) = a • (both (line Ω) R (wedge x y) +
    both R (line Ω) (wedge x y) + a • both R R (wedge x y))
  rw [both_wedge,cross_terms,both_wedge,hd x hx,hd y hy,wedge_scale_add]
  simp only [← bundle_apply,map_add,map_smul]
  simp only [bundle_apply,collapse,zero_add,smul_add,add_assoc]

theorem projected (Ω : H) (D R : X → H →L[ℝ] H) (P : H →L[ℝ] H) (a : X → ℝ)
    (ha : Tendsto a l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < a i)
    (hr : ∀ᶠ i in l, ‖R i‖ ≤ 1)
    (ht : ∀ x, Tendsto (fun i => R i x) l (𝓝 (P x)))
    (hd : ∀ᶠ i in l, ∀ x ∈ N, D i x = line Ω x + a i • R i x)
    {v : Space H} (hv : v ∈ skew N) :
    Tendsto (fun i => (a i)⁻¹ • both (D i) (D i) v) l
      (𝓝 ((both (line Ω) P + both P (line Ω)) v)) := by
  have hl (x : H) : Tendsto (fun _ : X => line Ω x) l (𝓝 (line Ω x)) := tendsto_const_nhds
  have h₁ := both_limit (hr.mono fun i hi =>
    mul_le_of_le_one_right (line Ω).opNorm_nonneg hi) hl ht v
  have h₂ := both_limit (hr.mono fun i hi =>
    mul_le_of_le_one_left (line Ω).opNorm_nonneg hi) ht hl v
  have h₃ := both_limit (hr.mono fun i hi =>
    (mul_le_of_le_one_right (R i).opNorm_nonneg hi).trans hi) ht ht v
  have h := (h₁.add h₂).add (ha.smul h₃)
  rw [zero_smul,add_zero] at h
  refine h.congr' ?_
  filter_upwards [hp,hd] with i hi he
  exact (expand Ω (D i) (R i) hi he hv).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Double
end
