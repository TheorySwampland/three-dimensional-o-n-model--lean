module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Algebra

/-! Package a scalar extension without changing its values anywhere on the common disk. Narrowing the disk commutes with all evaluations in the smaller domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

theorem on_axis (hx : |x| < r) : (x:ℂ) ∈ domain r := by
  simpa only [domain,Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hx

theorem axis (hx : (x:ℂ) ∈ domain r) : |x| < r := by
  simpa only [domain,Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hx

def entry (hr : 0 < r) (f : ℂ → ℂ) (h : AnalyticOnNhd ℂ f (domain r))
    (he : ∀ x : ℝ, |x| < r → (f x).im = 0) : Curve r := by
  let g := fun z => if z ∈ domain r then f z else f 0
  have hg (z : ℂ) (hz : z ∈ domain r) : g z = f z := ite_eq_left hz
  have h₀ : (0:ℂ) ∈ domain r := mem_ball_self hr
  refine ⟨g,fun z hz => (h z hz).congr ?_,fun x => ?_,fun z hz => ?_⟩
  · filter_upwards [isOpen_ball.eventually_mem hz] with w hw
    exact (hg w hw).symm
  · by_cases hx : (x:ℂ) ∈ domain r
    · rw [hg _ hx]
      exact he x (axis hx)
    rw [show g x = f 0 from ite_eq_right hx]
    simpa only [Complex.ofReal_zero] using he 0 (by simpa using hr)
  exact (ite_eq_right hz).trans (hg 0 h₀).symm

theorem entry_point (hr : 0 < r) (f : ℂ → ℂ) (h : AnalyticOnNhd ℂ f (domain r))
    (he : ∀ x : ℝ, |x| < r → (f x).im = 0) (hz : z ∈ domain r) :
    point z (entry hr f h he) = f z := ite_eq_left hz

theorem entry_read (hr : 0 < r) (f : ℂ → ℂ) (h : AnalyticOnNhd ℂ f (domain r))
    (he : ∀ x : ℝ, |x| < r → (f x).im = 0) (hx : |x| < r) :
    read x (entry hr f h he) = (f x).re :=
  congrArg Complex.re (entry_point hr f h he (on_axis hx))

def narrow (hs : 0 < s) (h : s ≤ r) (f : Curve r) : Curve s :=
  entry hs f.val (fun z hz => f.property.1 z (ball_subset_ball h hz))
    (fun x _ => f.property.2.1 x)

theorem narrow_point (hs : 0 < s) (h : s ≤ r) (f : Curve r) (hz : z ∈ domain s) :
    point z (narrow hs h f) = point z f := entry_point hs _ _ _ hz

theorem narrow_read (hs : 0 < s) (h : s ≤ r) (f : Curve r) (hx : |x| < s) :
    read x (narrow hs h f) = read x f :=
  congrArg Complex.re (narrow_point hs h f (on_axis hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
