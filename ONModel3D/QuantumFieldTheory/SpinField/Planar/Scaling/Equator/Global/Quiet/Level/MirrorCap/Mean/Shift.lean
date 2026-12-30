module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Mean.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Translate
import Mathlib.MeasureTheory.Group.Integral

/-! The expectation of a displaced hemispherical insertion under
the full source. Only the smooth weight in the pairing is displaced
after changing integration variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Mean

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Sphere (weight_pos weight_integrable smooth_weight cap cap_mem capMass capMass_pos
  capMass_eq cap_comm localWeight)
open Sphere.Probe (Below product patch)
open Sphere (half sample sample_ae sample_limit test valid le_weight exhaust weight_le)
open Sphere.Probe (valued valued_ae)
open Planar.Recovery.Plane (future)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Selection.Letter.Packet.Field.Annulus renaming move → shiftField

variable {Q : FieldLaw 2} {Δ c s : ℝ}
    (hu : Stress.UnitCovariance (Q.map fun ω => c • ω) Δ)
    (hm : FirstZero.RegularLaw (Q.map fun ω => c • ω))
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hc : Stress.ConformalLaw (Q.map fun ω => c • ω) Δ)

def mass (Δ : ℝ) (v : P) : ℝ :=
  ∫ x, future.indicator (Sphere.weight (3-Δ)) x * Sphere.weight Δ (x+v)

def shifted (v : P) (f : RealTest) : RealTest := SchwartzMap.compSubConstCLM ℝ v f

theorem shifted_apply (v : P) (f : RealTest) (x : P) : shifted v f x = f (x-v) := rfl

theorem shifted_window (v : P) {f : RealTest} (hf : Collision.Window f) :
    Collision.Window (shifted v f) :=
  ⟨hf.1.comp_homeomorph (Homeomorph.subRight v),fun x => hf.2 (x-v)⟩

include hΔ in
theorem shifted_tendsto (v : P) :
    Tendsto (fun n => ∫ x, shifted v (test (3-Δ) n) x * Sphere.weight Δ x)
      atTop (𝓝 (mass Δ v)) := by
  have he (n : ℕ) : (∫ x, shifted v (test (3-Δ) n) x * Sphere.weight Δ x) =
      ∫ x, test (3-Δ) n x * Sphere.weight Δ (x+v) := by
    rw [← integral_add_right_eq_self (fun x => shifted v (test (3-Δ) n) x * Sphere.weight Δ x) v]
    simp only [shifted_apply,add_sub_cancel_right]
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (Sphere.weight (3-Δ))
    (fun n => ((test (3-Δ) n).continuous.mul ((smooth_weight Δ).continuous.comp
      (continuous_id.add continuous_const))).aestronglyMeasurable)
    (weight_integrable (by linarith only [hΔ.2])) (fun n => .of_forall fun x => ?_) ?_
  · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ((valid (3-Δ) n).2 x) (weight_pos Δ (x+v)).le)]
    exact (mul_le_of_le_one_right ((valid (3-Δ) n).2 x) (weight_le hΔ.1.le (x+v))).trans (le_weight _ _ _)
  · exact .of_forall fun x => (tendsto_const_nhds.congr' (EventuallyEq.symm (exhaust (3-Δ) x))).mul_const _

variable {v : P} (hv : MeasurePreserving (shiftField v) Q.toMeasure Q.toMeasure)

def moved : Lp ℝ 2 Q.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℝ (shiftField v) hv (half hu)

theorem moved_ae : ⇑(moved hu hv) =ᵐ[Q.toMeasure] (half hu) ∘ shiftField v :=
  Lp.coeFn_compMeasurePreserving _ hv

include hΔ in
theorem moved_limit :
    Tendsto (fun n => valued hu (shifted v (test (3-Δ) n))) atTop (𝓝 (moved hu hv)) := by
  let A := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (shiftField v) hv
  refine (A.continuous.continuousAt.tendsto.comp (sample_limit hu hΔ)).congr fun n => Lp.ext ?_
  refine ((Lp.coeFn_compMeasurePreserving _ hv).trans
    (hv.quasiMeasurePreserving.ae_eq_comp (sample_ae hu n))).trans
    (EventuallyEq.trans ?_ (valued_ae hu _).symm)
  refine .of_forall fun x => ?_
  change c * x (SchwartzMap.compSubConstCLM ℝ v (componentTest 0 (test (3-Δ) n))) =
    c * x (componentTest 0 (shifted v (test (3-Δ) n)))
  rw [Disk.move_component,shifted]

include hc in
theorem moved_mean (T : ℝ) :
    ⟪tilt hu hm hΔ hz T,moved hu hv⟫_ℝ = mass Δ v * pressureSlope hu T := by
  refine tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_const_nhds (x := tilt hu hm hΔ hz T)).inner (𝕜 := ℝ) (moved_limit hu hΔ hv))
    ((shifted_tendsto hΔ v).mul_const _) (.of_forall fun n => ?_)
  exact test_mean hu hm hΔ hz hc (shifted_window v (valid _ _)) T

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Mean
