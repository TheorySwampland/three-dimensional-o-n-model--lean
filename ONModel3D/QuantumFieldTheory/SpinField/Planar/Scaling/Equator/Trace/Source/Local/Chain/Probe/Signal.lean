module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Marked.Table

/-! Realize both colors of the radial probes by one and the same
marked sensor profile and with its original amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Chain.Variation (Channel)
open Chain.Marked (external span probePlan axis first_expansion)
open Chain (globalProbe value)

variable {ν : Grid.Law} {z : Spacing → Spacing} {n r : ℕ} {h : ℝ}

def channel (ν : Grid.Law) (z : Spacing → Spacing) (n : ℕ)
    (h : ℝ) (x : Point 2) (d : Fin 2) : Channel :=
  { external ν z n h x 0 with color := d }

theorem field_color (B : Finset Site) (w : Site → ℝ) (d : Fin 2) (σ : SpinConfiguration 2) :
    Signal.field B w d σ = Signal.field B w 0 (color d σ) :=
  Finset.sum_congr rfl fun x _ => congrArg (w x * ·) (color_zero d σ x).symm

theorem initial (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 4 ≤ span n h) (x : Point 2) (d : Fin 2)
    (hr : ‖(n : ℝ) • x‖ + span n h / 2 ≤ r) :
    (probePlan ν n r).signal (channel ν z n h x d) =
      h ^ 4 • signal z (mesh n) h x d := by
  funext σ
  have he := congrFun (Chain.Marked.signal_initial (z := z) hν hn hh hℓ x 0 hr) (color d σ)
  simp only [ite_true] at he
  refine Eq.trans ?_ he
  rw [Chain.Variation.Plan.signal, Grid.Window.channel]
  exact field_color _ _ d σ

theorem first (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 4 ≤ span n h) (x : Point 2) (d : Fin 2) (a : Label)
    (hr : ‖(n : ℝ) • x‖ + span n h / 2 < r) (σ : SpinConfiguration 2) :
    (probePlan ν n r).first (channel ν z n h x d) a σ =
      ∑ b, value (globalProbe x b) (Chain.probe a) *
        (h ^ 4 • moving z (mesh n) h x b d) σ := by
  have he := Chain.Marked.first_initial (z := z) hν hn hh hℓ x 0 a hr (color d σ)
  simp only [ite_true] at he
  refine Eq.trans ?_ he
  rw [first_expansion, first_expansion]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [axis, Pi.smul_apply, smul_eq_mul, Grid.Window.channel]
  exact congrArg (_ * ·) (congrArg (_ * ·) (field_color _ _ d σ))

theorem axis_eq (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 4 ≤ span n h) (x : Point 2) (d : Fin 2) (i : Fin 3)
    (hr : ‖(n : ℝ) • x‖ + span n h / 2 < r) :
    axis (probePlan ν n r) (channel ν z n h x d) (0, i) =
      h ^ 4 • moving z (mesh n) h x (0, i) d := by
  funext σ
  have he := first (z := z) hν hn hh hℓ x d (0, i) hr σ
  rw [first_expansion] at he
  simpa [Fintype.sum_prod_type, Fin.sum_univ_two, value, globalProbe, Chain.probe, Pi.single_apply] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
