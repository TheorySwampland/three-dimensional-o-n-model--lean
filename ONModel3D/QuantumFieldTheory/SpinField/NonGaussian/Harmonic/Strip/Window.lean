module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip.Rectangle

/-! Glue cutoff limits on nested rectangles by their common real values. Two squared logarithmic cutoffs give a fourth power of the dyadic parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip

open Filter Set Metric NonzeroQFT
open ConstructiveQFT.Model.Ising3D.ScalingLimit (angularVerticalStrip)
open Critical.Rotation (window pane)
open scoped Topology
variable {p : ℝ → ℂ} {w b D s : ℝ} {F : ℕ → ℂ → ℂ}

open Complex

structure Steps (p : ℝ → ℂ) (w b d D : ℝ) (F : ℕ → ℂ → ℂ) : Prop where
  nonneg : 0 ≤ D
  diff : ∀ j z, z ∈ pane w b → DifferentiableAt ℂ (F j) z
  initial : ∀ z ∈ pane w b, ‖F 0 z‖ ≤ D
  step : ∀ j z, z ∈ pane w b → ‖F (j+1) z - F j z‖ ≤ D * 256^j
  edge : ∀ j (x : ℝ), |x| < w → ‖F (j+1) x - F j x‖ ≤
    D * 256^j * Real.exp (-Real.exp (loss d b + 128*4^j))
  trace : ∀ (x : ℝ), |x| < w → Tendsto (fun j => F j x) atTop (𝓝 (p x))

namespace Steps

variable {d : ℝ}

theorem analytic (h : Steps p w b d D F) (hw : 0 < w) (hb : 0 < b) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (window w b) ∧
      TendstoLocallyUniformlyOn F G atTop (window w b) := by
  apply exists_angular_cutoff_limit_of_real (window.isOpen w b) (window.convex w b)
    (lt_min hw one_pos) (window.ball_subset w hb)
    (fun j z hz => (h.diff j z (window.subset w b hz)).differentiableWithinAt)
    h.nonneg (show (0 : ℝ) ≤ 256 by norm_num) (by norm_num : (0:ℝ) < 128)
    (Real.exp_pos (loss d b))
  · exact Eventually.of_forall fun j z hz => h.step j z (window.subset w b hz)
  · exact Eventually.of_forall fun j x hx => by
      simpa only [Real.exp_add] using h.edge j x (lt_min_iff.mp hx).1

theorem identify (h : Steps p w b d D F) (hw : 0 < w) (hb : 0 < b)
    {a : ℝ} (ha : 0 < a) {G : ℂ → ℂ}
    (hg : DifferentiableOn ℂ G (window w a))
    (he : ∀ x : ℝ, |x| < w → G x = p x) :
    TendstoLocallyUniformlyOn F G atTop (window w b ∩ window w a) := by
  apply tendstoLocallyUniformlyOn_angular_cutoff_of_real
    ((window.isOpen w b).inter (window.isOpen w a))
    ((window.convex w b).inter (window.convex w a)) (lt_min hw one_pos)
    (subset_inter (window.ball_subset w hb) (window.ball_subset w ha))
    (fun j z hz => (h.diff j z (window.subset w b hz.1)).differentiableWithinAt)
    (hg.mono inter_subset_right) h.nonneg (show (0 : ℝ) ≤ 256 by norm_num) (by norm_num : (0:ℝ) < 128)
    (Real.exp_pos (loss d b))
  · exact Eventually.of_forall fun j z hz => h.step j z (window.subset w b hz.1)
  · exact Eventually.of_forall fun j x hx => by
      simpa only [Real.exp_add] using h.edge j x (lt_min_iff.mp hx).1
  · intro x hx
    rw [he x (lt_min_iff.mp hx).1]
    exact h.trace x (lt_min_iff.mp hx).1

/-- A common real trace identifies all the locally uniform limits, including
those obtained with different operator cutoffs at different heights. -/
theorem glue (hw : 0 < w)
    {A : Ioi (0 : ℝ) → ℝ} {u : Ioi (0 : ℝ) → ℕ → ℂ → ℂ}
    (h : ∀ b, Steps p w b.val d (A b) (u b)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (angularVerticalStrip 0 w) ∧
      (∀ x : ℝ, |x| < w → G x = p x) ∧
      ∀ b, TendstoLocallyUniformlyOn (u b) G atTop (window w b.val) := by
  choose g hd hl using fun b => (h b).analytic hw b.property
  have he (b : Ioi (0 : ℝ)) (x : ℝ) (hx : |x| < w) : g b x = p x :=
    tendsto_nhds_unique ((hl b).tendsto_at (window.real b.property hx)) ((h b).trace x hx)
  let a (z : ℂ) : Ioi (0 : ℝ) := ⟨|z.im|+1, by change 0 < |z.im|+1; positivity⟩
  let G (z : ℂ) := g (a z) z
  have ha {z : ℂ} (hz : |z.re| < w) : z ∈ window w (a z).val :=
    ⟨hz, by change |z.im| < |z.im|+1+1; linarith⟩
  have agree (b : Ioi (0 : ℝ)) : EqOn (g b) G (window w b.val) := by
    intro z hz
    exact tendsto_nhds_unique ((hl b).tendsto_at hz)
      (((h b).identify hw b.property (a z).property (hd (a z)) (he (a z))).tendsto_at
        ⟨hz, ha hz.1⟩)
  refine ⟨G, ?_, fun x hx => he (a x) x hx, fun b => (hl b).congr_right (agree b)⟩
  intro z hz
  have hmem := (window.isOpen w (a z).val).mem_nhds
    (ha (z := z) (by simpa [angularVerticalStrip] using hz))
  apply DifferentiableAt.differentiableWithinAt
  apply ((hd (a z)).differentiableAt hmem).congr_of_eventuallyEq
  filter_upwards [hmem] with z' hz' using (agree (a z) hz').symm


end Steps

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip
end
