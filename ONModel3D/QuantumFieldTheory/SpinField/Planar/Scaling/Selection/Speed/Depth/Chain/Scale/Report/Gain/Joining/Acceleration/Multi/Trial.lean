module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Slice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Replace only the initial row of a contraction. The scale and the full
layer update stay fixed, while all initial series fit the same ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

variable {ι E U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C b D γ L B : ℝ} {M : ℕ} {d : Data E U}
    {start : ℝ → U → E} {advance : ℝ → ℕ → E → E}
    (s : ι → Multi.Series U E) (hb : 0 < B) (h : ∀ i n, ‖(s i).terms n‖ ≤ B^n)
    (hj : ∀ i x, (s i).terms 1 (fun _ => (0,x)) = d.J x)

variable [CompleteSpace E]
include hb h hj

theorem Input.common_trials (a : Input C b D γ L (fun _ => d) start advance)
    (hs : Budget M C b D γ) :
    ∃ L' > (0:ℝ), ∃ r > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∀ i,
      Trial M C b D γ r (price C L' * ‖t‖) d ((s i).run t) (advance t) := by
  have hp := half_pos (mul_pos hs.slack_pos hs.rate_pos)
  obtain ⟨r,hr,ha⟩ := a.small _ hp
  obtain ⟨u,hu,hi⟩ := Multi.Series.common_slice s hb h hj hp
  obtain ⟨L',hL',h₀⟩ := Multi.Series.common_origin s hb h
  have ht : Tendsto (fun t : ℝ => 2*(price C L'*‖t‖)) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm.tendsto (0:ℝ)).const_mul (price C L')).const_mul 2
  have hm := lt_min hr hu
  refine ⟨L',hL',min r u,hm,?_⟩
  filter_upwards [ha,hi,h₀,a.linear,ht.eventually_le_const hm] with t h₁ h₂ h₃ h₄ he i
  refine ⟨hs,h₄,⟨h₁.zero,?_,?_⟩,he,?_⟩
  · exact fun x hx y hy => h₂ i x (hx.trans (min_le_right _ _)) y (hy.trans (min_le_right _ _))
  · exact fun j x hx y hy => h₁.layer j x (hx.trans (min_le_left _ _)) y
      (hy.trans (min_le_left _ _))
  · exact (mul_le_mul_of_nonneg_left (h₃ i) (by positivity : 0 ≤ 1+C^2)).trans_eq
      (by unfold price; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
