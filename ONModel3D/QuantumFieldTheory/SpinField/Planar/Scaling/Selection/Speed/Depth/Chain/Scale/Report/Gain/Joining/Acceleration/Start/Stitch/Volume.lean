module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Surface
import Mathlib.MeasureTheory.Function.Jacobian

/-! Integrate the transported root and oriented cut densities over measurable observation pieces in either chart, without assuming any uniform kernel bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open QFTInfra.Foundation (Point)
open MeasureTheory
open Spherical.Atlas (change openDomain)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z w : Spherical.Atlas.Space} {s : Set (Point 2)}
    {f g : Point 2 → E}

structure IntegralPair (s : Set (Point 2)) (z w : Spherical.Atlas.Space)
    (f g : Point 2 → E) : Prop where
  integrable : IntegrableOn g (change z w '' s) ↔ IntegrableOn f s
  integral : (∫ y in change z w '' s, g y) = ∫ x in s, f x

theorem integrate (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hs : MeasurableSet s)
    (ho : s ⊆ openDomain z w)
    (h : ∀ x ∈ s, (Spherical.Mixed.scale z w x).val^3 • g (change z w x) = f x) :
    IntegralPair s z w f g := by
  have hd : ∀ x ∈ s, HasFDerivWithinAt (change z w) (fderiv ℝ (change z w) x) s x :=
    fun _ hx => (Spherical.Atlas.change_diff hz hw (ho hx)).hasFDerivAt.hasFDerivWithinAt
  have hi := (Spherical.Atlas.change_injOn hz hw).mono ho
  constructor
  · refine (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      (volume : Measure (Point 2)) hs hd hi g).trans (integrableOn_congr_fun (fun x hx => ?_) hs)
    rw [Spherical.Atlas.change_jacobian hz hw (ho hx)]
    exact h x hx
  refine (integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure (Point 2)) hs hd hi g).trans (setIntegral_congr_fun hs (fun x hx => ?_))
  rw [Spherical.Atlas.change_jacobian hz hw (ho hx)]
  exact h x hx


def Across (S : Set Spherical.Atlas.Space) (z w : Spherical.Atlas.Space)
    (f g : Point 2 → E) : Prop :=
  (IntegrableOn g (Spherical.Atlas.chart w ⁻¹' S) ↔ IntegrableOn f (Spherical.Atlas.chart z ⁻¹' S)) ∧
    (∫ y in Spherical.Atlas.chart w ⁻¹' S, g y) =
      ∫ x in Spherical.Atlas.chart z ⁻¹' S, f x

open Spherical.Atlas (chart chart_continuous domain_ae change_image domain_open)

theorem across (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {S : Set Spherical.Atlas.Space}
    (hs : MeasurableSet S)
    (h : ∀ x ∈ openDomain z w, (Spherical.Mixed.scale z w x).val^3 • g (change z w x) = f x) :
    Across S z w f g := by
  have hv := integrate (f := f) (g := g) hz hw
    ((domain_open z w).measurableSet.inter ((chart_continuous z).measurable hs))
    Set.inter_subset_left (fun x hx => h x hx.1)
  have he (z w : Spherical.Atlas.Space) :
      volume.restrict (openDomain z w ∩ chart z ⁻¹' S) = volume.restrict (chart z ⁻¹' S) := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [domain_ae z w] with x hx
    exact ⟨And.right,fun ht => ⟨hx,ht⟩⟩
  obtain ⟨hi,hh⟩ := hv
  unfold IntegrableOn at hi
  rw [change_image hz hw,he,he] at hi hh
  exact ⟨hi,hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
