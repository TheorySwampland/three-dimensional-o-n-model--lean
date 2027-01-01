module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Test

/-! Complexify a single real analytic Banach-valued input once. Every bounded linear reading then lives on the same disk and carries the same norm bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

open Acceleration.Scalar (Hull embed embed_norm extend_germ test test_embed test_norm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E}

def line : ℂ →L[ℂ] Hull ℝ :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (embed ℝ 1)

theorem line_axis (x : ℝ) : line x = embed ℝ x := by
  change (x:ℂ) • embed ℝ 1 = _
  rw [Complex.coe_smul,← map_smul (embed ℝ),smul_eq_mul,mul_one]

theorem complexify (h : AnalyticAt ℝ f 0) :
    ∃ g : ℂ → Hull E, AnalyticAt ℂ g 0 ∧ ∀ x : ℝ, g x = embed E (f x) := by
  obtain ⟨g,hg,he⟩ := extend_germ h
  exact ⟨g ∘ line,hg.comp_of_eq (line.analyticAt _) (map_zero _),
    fun x => by rw [Function.comp_apply,line_axis,he]⟩

theorem readings (h : AnalyticAt ℝ f 0) :
    ∃ r > (0:ℝ), ∃ C ≥ (1:ℝ), C = ‖f 0‖ + 1 ∧ ∀ L : E →L[ℝ] ℝ, ∃ q : Curve r,
      (∀ x : ℝ, |x| < r → read x q = L (f x)) ∧
      ∀ z ∈ domain r, ‖point z q‖ ≤ ‖L‖ * C := by
  obtain ⟨g,hg,he⟩ := complexify h
  let C := ‖g 0‖ + 1
  have h₀ : ‖g 0‖ < C := lt_add_one _
  obtain ⟨r,hr,hf⟩ := Metric.mem_nhds_iff.mp
    (hg.eventually_analyticAt.and (hg.continuousAt.tendsto.norm.eventually (gt_mem_nhds h₀)))
  have ht (z : ℂ) (hz : z ∈ domain r) : AnalyticAt ℂ g z ∧ ‖g z‖ < C := hf hz
  have ha₀ : g 0 = embed E (f 0) := by simpa only [Complex.ofReal_zero] using he 0
  have heC : C = ‖f 0‖ + 1 := by rw [show C = ‖g 0‖ + 1 from rfl,ha₀,embed_norm]
  refine ⟨r,hr,C,le_add_of_nonneg_left (norm_nonneg _),heC,fun L => ?_⟩
  let F := test L ∘ g
  have hF : AnalyticOnNhd ℂ F (domain r) := fun z hz =>
    ((test L).analyticAt _).comp (ht z hz).1
  have ha (x : ℝ) : F x = (L (f x) : ℂ) := by simp only [F,Function.comp_apply,he,test_embed]
  have hw (x : ℝ) (_ : |x| < r) : (F x).im = 0 := by rw [ha,Complex.ofReal_im]
  refine ⟨entry hr F hF hw,fun x hx => ?_,fun z hz => ?_⟩
  · rw [entry_read hr F hF hw hx,ha,Complex.ofReal_re]
  rw [entry_point hr F hF hw hz]
  exact (test L).le_of_opNorm_le_of_le (test_norm _) (ht z hz).2.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
