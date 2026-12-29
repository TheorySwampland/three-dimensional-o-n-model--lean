module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Trial

/-! Reality of a profile gives equal norms on the two boundary lines.
The common norm also bounds its entire strip extension. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set Spectral
open scoped ContDiff Topology

variable {g : ℝ → ℝ} {q : ℝ} {z : ℂ}

open UniqueCFT.Modular.Borchers
open UniqueCFT.Modular.Inclusion (base_point top_point)
open scoped ComplexConjugate Real

theorem trial_bounded (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hp : tsupport g ⊆ Ioi 0) : Half.Bounded (trial q g) := by
  have ht := trial_continuous hq hg hc hp
  have hm : MapsTo (fun t : ℝ => (t:ℂ)*I) (Icc 0 π) strip := by
    intro t h
    change 0 ≤ ((t:ℂ)*I).im ∧ ((t:ℂ)*I).im ≤ π
    simpa using (show 0 ≤ t ∧ t ≤ π from h)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ht.comp (continuous_ofReal.mul continuous_const).continuousOn hm)
  refine Half.Bounded.of_bound (trial_diff hq hg hc hp) ht (B := C) fun z hz => ?_
  have hu := hC z.im hz
  change ‖trial q g (z.im*I)‖ ≤ C at hu
  rw [trial_norm hq hg hc hp (hm hz)] at hu
  rw [trial_norm hq hg hc hp hz]
  simpa using hu

theorem negative (g : ℝ → ℝ) (x : ℝ) : value g (-x) = conj (value g x) := by
  rw [value,value,← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  rw [map_mul,conj_ofReal,← exp_conj,map_mul,map_mul,conj_I,conj_ofReal,conj_ofReal,
    neg_mul,mul_neg]

theorem trial_maximum (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hp : tsupport g ⊆ Ioi 0) (hz : z ∈ strip) :
    ‖trial q g z‖ ≤ ‖vector q g 1‖ := by
  apply (trial_bounded hq hg hc hp).maximum _ _ hz
  · intro t
    simp [trial_norm hq hg hc hp (base_point t)]
  intro t
  rw [trial_norm hq hg hc hp (top_point t)]
  simp only [add_im,ofReal_im,mul_im,I_im,I_re,ofReal_re,mul_one,mul_zero,zero_add,
    add_zero,Complex.exp_pi_mul_I]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [Plane.square (vector_value hq hg hc hp (z := -1) (by simp) (by simp)),
    Plane.square (vector_value hq hg hc hp (z := 1) (by simp) one_ne_zero)]
  exact le_of_eq (integral_congr_ae (.of_forall fun x => by simp [negative]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
