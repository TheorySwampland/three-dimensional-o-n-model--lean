module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Shift.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Stack.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Translation of a general smooth density changes the reading
by a signed test. Control it with the sum of a disappearing band
and a small multiple of a translated spherical weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Heat

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff
open Sphere (weight weight_pos)
open Planar.Recovery.Plane (future)
open Selection.Letter.Packet.Field.Annulus renaming move → shiftField
open MirrorCap.Mean (shifted shifted_window shifted_apply)
open MirrorCap.Shift (tick before cutoff_absent band band_apply band_compact band_mem band_exhaust)

structure Smooth (d A C : ℝ) (F : Point 2 → ℝ) : Prop where
  upper : Upper d A F
  smooth : ContDiff ℝ ∞ F
  move : ∀ s ∈ Ioc (0:ℝ) 1, ∀ x ∈ future, |F x - F (x + tick s)| ≤ C*s*Sphere.weight d x

variable {Δ d A C s : ℝ} {F : Point 2 → ℝ}

def overlap (h : Smooth d A C F) (s : ℝ) (n : ℕ) : RealTest :=
  let f := fun x => F (x+tick s)
  have hd : ContDiff ℝ ∞ (fun x => f x * curb n x) :=
    (h.smooth.comp (contDiff_id.add contDiff_const)).mul (curb_smooth n)
  shifted (tick s) ((Upper.cut_compact f n).toSchwartzMap hd)

def face (h : Smooth d A C F) (s : ℝ) (n : ℕ) : RealTest :=
  let f := fun x => F x * (1 - curb n (x - tick s))
  have hd : ContDiff ℝ ∞ (fun x => f x * curb n x) :=
    (h.smooth.mul (contDiff_const.sub
      ((curb_smooth n).comp (contDiff_id.sub contDiff_const)))).mul (curb_smooth n)
  (Upper.cut_compact f n).toSchwartzMap hd

def kept (h : Smooth d A C F) (s : ℝ) (n : ℕ) := overlap h s n + face h s n

theorem kept_apply (h : Smooth d A C F) (s : ℝ) (n : ℕ) (x : Point 2) :
    kept h s n x = F x * curb n (x - tick s) + F x * (1 - curb n (x - tick s)) * curb n x := by
  change F (x-tick s+tick s) * curb n (x - tick s) +
    F x * (1 - curb n (x - tick s)) * curb n x = _
  rw [sub_add_cancel]

theorem kept_compact (h : Smooth d A C F) (s : ℝ) (n : ℕ) : HasCompactSupport ⇑(kept h s n) :=
  ((Upper.cut_compact (fun x => F (x+tick s)) n).comp_homeomorph (Homeomorph.subRight (tick s))).add
    (Upper.cut_compact (fun x => F x * (1-curb n (x-tick s))) n)

theorem kept_exhaust (h : Smooth (3-Δ) A C F) (hs : 0 ≤ s) :
    Exhausts Δ A (kept h s) (future.indicator F) := by
  have he (n x) : kept h s n x ∈ Icc 0 (F x) := by
    rw [kept_apply]
    have hh := mul_nonneg (h.upper.nonneg x) (sub_nonneg.mpr (curb_le n (x-tick s)))
    refine ⟨add_nonneg (mul_nonneg (h.upper.nonneg x) (curb_nonneg _ _))
      (mul_nonneg hh (curb_nonneg _ _)),?_⟩
    exact (add_le_add le_rfl (mul_le_of_le_one_right hh (curb_le _ _))).trans_eq (by ring)
  refine ⟨fun n => ⟨kept_compact h s n,fun x => (he n x).1⟩,
    fun n x => (he n x).2.trans (h.upper.le x),fun x => tendsto_const_nhds.congr' ?_⟩
  by_cases hx : x ∈ future
  · filter_upwards [curb_eventually hx] with n hn
    rw [kept_apply,hn,indicator_of_mem hx]
    ring
  have hh : x-tick s ∉ future := fun h => hx (hs.trans_lt ((before s x).mp h))
  exact .of_forall fun n => by
    dsimp only
    rw [kept_apply,cutoff_absent hx,cutoff_absent hh,indicator_of_notMem hx,mul_zero,mul_zero,add_zero]

def cover (d A C s : ℝ) (n : ℕ) : RealTest :=
  (C*s) • shifted (tick s) (Sphere.test d n) + A • MirrorCap.Shift.band d s n

theorem cover_window (hA : 0 ≤ A) (hC : 0 ≤ C) (hs : 0 ≤ s) (d : ℝ) (n : ℕ) :
    Collision.Window (cover d A C s n) := by
  have h := shifted_window (tick s) (Sphere.valid d n)
  have hb : Collision.Window (MirrorCap.Shift.band d s n) := ⟨band_compact _ _ _,fun x => (band_mem _ _ n x).1⟩
  exact Sphere.Probe.sum_window (Sphere.Probe.smul_window (mul_nonneg hC hs) h)
    (Sphere.Probe.smul_window hA hb)

theorem cover_le (h : Smooth d A C F) (hs : s ∈ Ioc (0:ℝ) 1) (n : ℕ) (x : Point 2) :
    |shifted (tick s) (h.upper.cut n) x - kept h s n x| ≤ cover d A C s n x := by
  rw [shifted_apply,Upper.cut_apply,kept_apply,← sub_sub,← sub_mul,
    cover,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    shifted_apply,Hemisphere.test_eq,Upper.cut_apply,band_apply]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (curb_nonneg _ _),← mul_assoc]
    by_cases hx : x-tick s ∈ future
    · have hm := h.move s hs _ hx
      rw [sub_add_cancel] at hm
      exact mul_le_mul_of_nonneg_right hm (curb_nonneg _ _)
    rw [cutoff_absent hx,mul_zero,mul_zero]
  · have hp := sub_nonneg.mpr (curb_le n (x-tick s))
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (h.upper.nonneg x) hp) (curb_nonneg _ _)),
      ← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.upper.le x) hp) (curb_nonneg _ _)

variable {Q : FieldLaw 2} {c : ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {X : Lp ℝ 2 Q.toMeasure}

theorem moved (v : Point 2) (hv : MeasurePreserving (shiftField v) Q.toMeasure Q.toMeasure)
    {f : ℕ → RealTest} (h : Tendsto (fun n => reading hu (f n)) atTop (𝓝 X)) :
    Tendsto (fun n => reading hu (shifted v (f n))) atTop (𝓝 (Lp.compMeasurePreserving _ hv X)) := by
  let M := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (shiftField v) hv
  refine (M.continuous.continuousAt.tendsto.comp h).congr fun n => Lp.ext ?_
  refine ((Lp.coeFn_compMeasurePreserving _ hv).trans
    (hv.quasiMeasurePreserving.ae_eq_comp (reading_ae hu (f n)))).trans
    (EventuallyEq.trans ?_ (reading_ae hu _).symm)
  refine .of_forall fun x => ?_
  change c * x (SchwartzMap.compSubConstCLM ℝ v (componentTest 0 (f n))) =
    c * x (componentTest 0 (shifted v (f n)))
  rw [Disk.move_component,shifted]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Heat
end
