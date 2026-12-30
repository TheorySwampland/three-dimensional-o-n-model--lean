module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slot.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Travel.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Support
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Travel.Time
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Travel.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Differentiating a reading along a moving configuration.
The variation of the plane vector only needs joint continuity
of the measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace

namespace Experiment

variable {u : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Experiment u P H) {n : ℕ} {z : Config 2 n} {v : ℝ → H} {x : H}
    {B t a : ℝ} {Λ : Table →ₗ[ℝ] ℝ}

open Thermal.Exclusion.Delete.Exterior hiding cut
open Thermal.Exclusion.Delete.Exterior.Shell (Slots Entry Valid)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready chart)
open Window (point centre extent budget probes)
open Packing (sites)

variable {ρ D L e : ℝ} {s : Slots}

open Thermal.Exclusion.Delete.Exterior.Shell (region velocity)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (agreement inner_fixed shear)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow renaming work → shearWork
open Planar.Stress (Tensor)
open Planar.Stress.Fixed (contraction)
open scoped ContDiff

variable {y : Point 2}

open Travel (field)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (killing)

theorem mixed_deriv {Z : ℝ → Config 2 n} {w : ℝ → H} {z' : Config 2 n} {w' : H}
    (η : Fin n → Mark) (hz : E.Clear a (Z t)) (hZ : HasDerivAt Z z' t)
    (hw : HasDerivAt w w' t) :
    HasDerivAt (fun r => E.mixed a η (Z r) (w r))
      (fderiv ℝ (fun y => E.mixed a η y (w t)) (Z t) z' + E.mixed a η (Z t) w') t := by
  have h₁ := (E.derivative hz η (w t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hZ
  rw [hasDerivAt_iff_tendsto_slope] at h₁ hw ⊢
  have h₂ := E.moving hz η (hZ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hw
  refine (h₁.add h₂).congr fun r => ?_
  simp only [slope_def_module,Function.comp_apply,map_smul,map_sub,smul_eq_mul]
  ring

omit [CompleteSpace H] [CompleteSpace P.E] in
theorem slot_motion (hr : Ready ρ t) (hs : Valid s) :
    Flux.Motion (2*E.b) E.Δ (labels s) (centre E.b s ρ t) (field E.b s ρ t) 0 := by
  refine ⟨Travel.field_smooth hr _ _,?_,fun i => ⟨_,.entry _ _,Travel.field_site E.positive hr hs i⟩⟩
  intro y hy
  have hv : ‖y‖ ≤ 10*(2*E.b) := not_lt.mp hy
  exact ((continuous_norm.tendsto y).eventually_lt_const
    (show ‖y‖ < 30*E.b by linarith only [hv,E.positive])).mono fun _ hz =>
      Travel.field_small E.positive hr hs hz

omit [CompleteSpace H] [CompleteSpace P.E] in
theorem slot_velocity (hr : Ready ρ t) (hs : Valid s) :
    HasDerivAt (centre E.b s ρ) (field E.b s ρ t ∘ centre E.b s ρ t) t :=
  hasDerivAt_pi.mpr fun i => Travel.centre_deriv E.positive hr hs i

omit [CompleteSpace H] [CompleteSpace P.E] in
theorem slot_ends (hr : Ready ρ t) (hs : Valid s) :
    Flux.Ends (field E.b s ρ t) (ρ*E.b) (100*E.b) :=
  Travel.field_outer E.positive hr hs

omit [CompleteSpace H] [CompleteSpace P.E] in
theorem slot_outer (hr : Ready ρ t) (hs : Valid s)
    (hy : y ∈ tsupport (shear (field E.b s ρ t))) : ‖y‖ ≤ 100*E.b := by
  by_contra! h
  exact Flux.locally_flat ((E.slot_ends hr hs).nearby h) (killing _) hy

omit [CompleteSpace H] [CompleteSpace P.E] in
theorem slot_clear (hρ : 2^32 < ρ) (hr : Ready ρ t) (hs : Valid s) :
    ∀ y ∈ tsupport (shear (field E.b s ρ t)),
      E.Clear (ρ*E.b/4) (Fin.cons y (centre E.b s ρ t)) :=
  E.shear_clear (E.centre_clear hρ hr hs) (E.slot_motion hr hs)
    (fun _ hy => by linarith only [E.far hρ,E.slot_outer hr hs hy,E.positive])

omit [CompleteSpace H] [CompleteSpace P.E] in
theorem slot_work (hρ : 2^32 < ρ) (hr : Ready ρ t) (hs : Valid s) (x : H) :
    (∫ y, shearWork (E.added ρ t s x) (Flow.rigid (sites s) ρ t) y) =
      (E.b^3)^s.length * E.action (ρ*E.b/4) (labels s) (centre E.b s ρ t) x
        (shear (field E.b s ρ t)) := by
  let f := shearWork (E.response (ρ*E.b/4) (labels s) (centre E.b s ρ t) x) (field E.b s ρ t)
  have hb := E.positive
  have hi := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y => f (E.b • y)) hb.le
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  simp only [smul_inv_smul₀ hb.ne',hdim,smul_eq_mul] at hi
  change _ = _ * ∫ y, f y
  rw [hi,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  rw [shearWork,← Travel.field_shear hb hr]
  by_cases hz : shear (field E.b s ρ t) (E.b • y) = 0
  · simp [f,shearWork,contraction,hz]
  rw [E.added_eq (E.slot_clear hρ hr hs _ (subset_tsupport _ hz))]
  simp only [f,shearWork,contraction,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,pow_succ]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem path_deriv (hρ : 2^32 < ρ) (hr : Ready ρ t) (hs : Valid s) {x w : H}
    (hw : HasDerivAt (Contour.wave E.J E.l E.p (ρ*E.b) x) w t)
    (he : let a := ρ*E.b
          let z := centre E.b s ρ t
          let v := Contour.wave E.J E.l E.p a x t
          fderiv ℝ (fun y => E.mixed (a/4) (labels s) y v) z (field E.b s ρ t ∘ z) +
            E.mixed (a/4) (labels s) z w = E.action (a/4) (labels s) z v (shear (field E.b s ρ t))) :
    HasDerivAt (E.path ρ x s)
      (∫ y, shearWork (E.added ρ t s (Contour.wave E.J E.l E.p (ρ*E.b) x t))
        (Flow.rigid (sites s) ρ t) y) t := by
  rw [E.slot_work hρ hr hs,← he]
  exact (E.mixed_deriv _ (E.centre_clear hρ hr hs) (E.slot_velocity hr hs) hw).const_mul _

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
