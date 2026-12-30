module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Probe.Signal

/-! Both components of a magnetic insertion use the same thermal template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Posterior
open Stress.Fixed.Construction.Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)
open Equator.Trace.Source.Local.Report.External (channel signal moving color field_color)
open Chain.Variation (Channel)
open Chain.Marked (external span probePlan axis first_expansion)
open Chain (globalProbe value)

variable {β : ℝ}
variable {ν : Grid.Law} {z : Spacing → Spacing} {n r : ℕ} {h : ℝ}

theorem initial (hν : Detect.Row β ν) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 4 ≤ span n h) (x : Point 2) (d : Fin 2)
    (hr : ‖(n : ℝ) • x‖ + span n h / 2 ≤ r) :
    (probePlan ν n r).signal (channel ν z n h x d) =
      h ^ 4 • signal z (mesh n) h x d := by
  funext σ
  have he := congrFun (Detect.Mesh.Chain.Marked.signal_initial (z := z) hν hn hh hℓ x 0 hr) (color d σ)
  simp only [ite_true] at he
  refine Eq.trans ?_ he
  rw [Chain.Variation.Plan.signal, Grid.Window.channel]
  exact field_color _ _ d σ

theorem first (hν : Detect.Row β ν) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 4 ≤ span n h) (x : Point 2) (d : Fin 2) (a : Label)
    (hr : ‖(n : ℝ) • x‖ + span n h / 2 < r) (σ : SpinConfiguration 2) :
    (probePlan ν n r).first (channel ν z n h x d) a σ =
      ∑ b, value (globalProbe x b) (Chain.probe a) *
        (h ^ 4 • moving z (mesh n) h x b d) σ := by
  have he := Detect.Mesh.Chain.Marked.first_initial (z := z) hν hn hh hℓ x 0 a hr (color d σ)
  simp only [ite_true] at he
  refine Eq.trans ?_ he
  rw [first_expansion, first_expansion]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [axis, Pi.smul_apply, smul_eq_mul, Grid.Window.channel]
  exact congrArg (_ * ·) (congrArg (_ * ·) (field_color _ _ d σ))

theorem axis_eq (hν : Detect.Row β ν) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 4 ≤ span n h) (x : Point 2) (d : Fin 2) (i : Fin 3)
    (hr : ‖(n : ℝ) • x‖ + span n h / 2 < r) :
    axis (probePlan ν n r) (channel ν z n h x d) (0, i) =
      h ^ 4 • moving z (mesh n) h x (0, i) d := by
  funext σ
  have he := first (z := z) hν hn hh hℓ x d (0, i) hr σ
  rw [first_expansion] at he
  simpa [Fintype.sum_prod_type, Fin.sum_univ_two, value, globalProbe, Chain.probe, Pi.single_apply] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External
end
