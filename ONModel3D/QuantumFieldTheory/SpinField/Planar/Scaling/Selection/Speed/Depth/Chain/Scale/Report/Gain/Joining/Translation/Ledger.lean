module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Volume
import Mathlib.Analysis.Analytic.Constructions

/-! Common attachment cutoffs for two finite trials at every prescribed order and number of marked sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Metric
open Finset hiding expect

variable {A : Type} [MeasurableSpace A] {T : ℕ → Tilt A} {s δ K : ℝ}

/-- Only the retained early terms need to be paired. Both cutoffs use the depth of the
smaller trial. The supports are sparse, with a separate bound on their diameter. -/
def Ledger (T : ℕ → Tilt A) (s : ℝ) : Prop :=
  ∀ p k : ℕ, ∃ (B c : ℝ) (d h : ℕ), 1 ≤ B ∧ 0 < c ∧ ∀ᶠ m in atTop,
    ∀ n : ℕ, 8*n ≤ m → ∀ l ≥ m,
    ∀ {V : Finset Site}, V ⊆ window n → V.card ≤ p →
    ∀ a : ℕ, (∃ u, V ⊆ StatisticalMechanics.move u (window a)) →
    ∀ {f : Test A}, Reads V f → ∃ x z : ℂ → ℂ,
      Cut s B c m a ((T m).mean ∅ f) x ∧ Cut s B c m a ((T l).mean ∅ f) z ∧
      ∀ r ≤ k, Early m d h B c (jet x r) (jet z r)

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]

theorem Tilt.Disk.mean_regular {T : Tilt A} (h : T.Disk δ K)
    (hs : s ≤ δ) (hp : ∀ z ∈ ball (0:ℂ) s, T.partition z ≠ 0)
    {V : Finset Site} {f : Test A} (hf : Reads V f) :
    DifferentiableOn ℂ (T.mean ∅ f) (ball 0 s) := by
  intro z hz
  have ha (w : Site → A) : AnalyticAt ℂ (T.raw ∅ w) z :=
    Finset.analyticAt_fun_prod _ fun x _ =>
      analyticAt_const.add ((h.smooth x _).analyticOnNhd isOpen_ball z (ball_subset_ball hs hz))
  have hv := scan_analytic T.base (T.raw_support ∅) ha
  have hu (w : Site → A) : AnalyticAt ℂ (T.pay ∅ w) z := (ha w).div hv (hp z hz)
  have he : DependsOn (fun w u => (f w:ℂ) * T.pay ∅ w u) (↑(V ∪ (T.zone \ ∅)) : Set Site) := by
    intro w w' he
    have h₁ := hf.support (fun i hi => he i (mem_union_left _ hi))
    have h₂ := T.pay_support ∅ (fun i hi => he i (mem_union_right _ hi))
    dsimp only
    rw [h₁,h₂]
  exact (scan_analytic T.base he (fun w => analyticAt_const.mul (hu w))).differentiableAt.differentiableWithinAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
