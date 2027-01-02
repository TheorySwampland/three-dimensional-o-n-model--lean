module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Lift

/-! One complex ball gives a disk for every real unit direction.
Control both the value and its distance to the central value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

namespace Ray

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

open Acceleration.Scalar (Hull embed embed_norm extend_germ test test_embed test_norm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : U → E}

def axis (v : U) : ℂ →L[ℂ] Hull U :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (embed U v)

theorem axis_real (v : U) (x : ℝ) : axis v x = embed U (x • v) := by
  change (x:ℂ) • embed U v = _
  rw [Complex.coe_smul,map_smul]

theorem readings (h : AnalyticAt ℝ f 0) :
    ∃ r > (0:ℝ), ∀ v : U, ‖v‖ ≤ 1 → ∀ L : E →L[ℝ] ℝ, ∃ q : Curve r,
      (∀ x : ℝ, |x| < r → read x q = L (f (x • v))) ∧
      (∀ z ∈ domain r, ‖point z q‖ ≤ ‖L‖ * (‖f 0‖+1)) ∧
      ∀ z ∈ domain r, ‖point z q - (L (f 0) : ℂ)‖ ≤ ‖L‖ := by
  obtain ⟨g,hg,he⟩ := extend_germ h
  have h₀ : g 0 = embed E (f 0) := by simpa only [map_zero] using he 0
  obtain ⟨r,hr,hf⟩ := Metric.mem_nhds_iff.mp
    (hg.eventually_analyticAt.and
      (hg.continuousAt.tendsto.eventually (ball_mem_nhds _ zero_lt_one)))
  refine ⟨r,hr,fun v hv L => ?_⟩
  have ht (z : ℂ) (hz : z ∈ domain r) :
      AnalyticAt ℂ g (axis v z) ∧ ‖g (axis v z) - g 0‖ ≤ 1 := by
    have ha : ‖axis v z‖ ≤ ‖z‖ := by
      change ‖z • embed U v‖ ≤ _
      rw [norm_smul,embed_norm]
      exact mul_le_of_le_one_right (norm_nonneg _) hv
    obtain ⟨hu,hd⟩ := hf (mem_ball_zero_iff.mpr (ha.trans_lt (mem_ball_zero_iff.mp hz)))
    have hd' : dist (g (axis v z)) (g 0) < 1 := hd
    rw [dist_eq_norm] at hd'
    exact ⟨hu,hd'.le⟩
  let F := test L ∘ (g ∘ axis v)
  have hF : AnalyticOnNhd ℂ F (domain r) := fun z hz =>
    ((test L).analyticAt _).comp ((ht z hz).1.comp ((axis v).analyticAt z))
  have ha (x : ℝ) : F x = (L (f (x • v)) : ℂ) := by
    simp only [F,Function.comp_apply,axis_real,he,test_embed]
  have hw (x : ℝ) (_ : |x| < r) : (F x).im = 0 := by rw [ha,Complex.ofReal_im]
  refine ⟨entry hr F hF hw,fun x hx => ?_,fun z hz => ?_,fun z hz => ?_⟩
  · rw [entry_read hr F hF hw hx,ha,Complex.ofReal_re]
  · rw [entry_point hr F hF hw hz]
    refine (test L).le_of_opNorm_le_of_le (test_norm _) ?_
    rw [add_comm]
    refine (norm_le_norm_sub_add (g (axis v z)) (g 0)).trans
      (add_le_add (ht z hz).2 ?_)
    rw [h₀,embed_norm]
  rw [entry_point hr F hF hw hz,← test_embed,h₀.symm]
  change ‖test L (g (axis v z)) - test L (g 0)‖ ≤ _
  rw [← map_sub]
  exact ((test L).le_of_opNorm_le_of_le (test_norm _) (ht z hz).2).trans_eq (mul_one _)

end Ray

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
