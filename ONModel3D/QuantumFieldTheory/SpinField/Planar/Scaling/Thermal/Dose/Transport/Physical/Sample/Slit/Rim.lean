module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Sandwich
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Pole
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! Two calibrated insertions on opposite sides of an interval
have a common transverse reflection bound, at any sufficiently small
positive radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum predict)
open Cross.Plane (State heat rep value)
open Transfer (plane)
open Rank (Patch element)
open Positive.Opposite (reverse)
open FixedCenter.Large.Projection (lift inner_lift)
open InnerProductSpace (rankOne)
open ContinuousLinearMap (adjoint)
open Stiffness.Markov (upper lower reindex mirror)

variable {h : ℕ} {X Y : Observable}

open Selection.Threshold (Fiber)
open Cone (Realizes Acts Member)
open Positive.Cross (Frame)
open Positive.Cross.Ratio (frame step)
open Delete.Exterior (Motion System)
open Mixing (RegularHeat Advances)

variable {ι : Type} {l : Filter ι} {U : Ultrafilter ι}
    {P : Fiber} [CompleteSpace P.E] {F : Frame P l} {A : Frame P (U : Filter ι)}
    {G : Motion P} {J : ℕ} {b a t : ℝ} {N m : ι → ℕ}
    {v : ι → State} {x y o : P.E} {T : P.E →L[ℝ] P.E}

open Thermal.Dose.Transport.Physical.Sample.Tilt (endSite Between joint)
open Stress.Fixed (IsBoundedObservable)
open Wall.Separation.Patch.Density.Retreat (AtSite price)

variable {δ r s : ℝ} {R S : P.E →L[ℝ] P.E} {Y₀ : ι → Observable}

namespace Lift

variable (L : Lift (frame A G a) N a T)
    (K : Lift (frame A G a) N a R)
    (hs : System A G N J b) (hn : Tendsto N (U : Filter ι) atTop)
    (hh : RegularHeat P) (ha : 0 < a)
    (ho : Realizes (frame A G a) (fun _ => origin) o)

def early (i : ι) := reverse (L.sample i)

def late (s : ℝ) (i : ι) := atTime (Thermal.Dose.Transport.Physical.Sample.Tilt.cut s (N i)) (L.sample i)

def weight (s : ℝ) (i : ι) (σ : SpinConfiguration 2) := L.early i σ * K.late s i σ

theorem early_nonneg (i : ι) (σ : SpinConfiguration 2) :
    0 ≤ L.early i σ := read_nonneg _ (L.kernel i) (reindex (mirror 2 0) σ)

theorem late_nonneg (s : ℝ) (i : ι) (σ : SpinConfiguration 2) :
    0 ≤ L.late s i σ := read_nonneg _ (L.kernel i) (shift (endSite s (N i)) σ)

theorem early_site (i : ι) (hi : (L.kernel i).Bound 1) :
    AtSite (radius a (N i)) 1 0 (L.early i) := by
  refine ⟨L.early i,IsBoundedObservable.of_continuous (L.early i).continuous,
    Mixing.Purify.reverse_box (read_depends (L.width i) (L.kernel i)),?_,?_⟩
  · rw [early,Mixing.Purify.reverse_price]
    exact L.price i hi
  funext σ
  refine congrArg (L.early i) ?_
  funext z
  change σ z = σ (0 + z)
  rw [zero_add]

theorem late_site (s : ℝ) (i : ι) (hi : (L.kernel i).Bound 1) :
    AtSite (radius a (N i)) 1 (endSite s (N i)) (L.late s i) :=
  ⟨L.sample i,IsBoundedObservable.of_continuous (L.sample i).continuous,
    read_depends (L.width i) (L.kernel i),L.price i hi,rfl⟩

private theorem radius_bound {m : ℕ} (ha : 0 < a) (ht : 192*a ≤ t) (hm : 1 ≤ a*m) :
    32*(radius a m:ℤ) ≤ Thermal.Dose.Transport.Physical.Sample.Tilt.cut t m := by
  have he : (radius a m:ℝ) ≤ 6*a*m := by
    rw [radius,size,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hm,Nat.ceil_lt_add_one (show 0 ≤ 2*a*m by positivity)]
  have hf : 32*radius a m ≤ ⌊t*m⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [he,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) m)]
  unfold Thermal.Dose.Transport.Physical.Sample.Tilt.cut
  exact_mod_cast hf

include hn ha in
theorem between (hδ : 384*a ≤ δ) (hs' : 192*a ≤ s) :
    Between (U : Filter ι) N δ (L.weight K s) := by
  obtain ⟨C,_,hc⟩ := Wall.Separation.Patch.Density.Retreat.price Current.bounded_twist 2 (by norm_num : (0:ℝ) < 1)
  have hm := (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop ha
  have hr := radius_large ha hn
  refine ⟨max 1 C,le_max_left ..,?_⟩
  filter_upwards [L.good,K.good,hm.eventually_ge_atTop 1,hr.eventually hc,
    hr.eventually_gt_atTop 0] with i hi hj hi' hp hr'
  refine joint (L.early_site i hi.2.2.2) (K.late_site s i hj.2.2.2) (L.early_nonneg i)
    (K.late_nonneg s i) hp (by simp [endSite]) (radius_bound ha (by linarith) hi') ?_
    (Int.ofNat_lt.mpr hr')
  rw [endSite,Pi.single_eq_same]
  exact radius_bound ha hs' hi'

end Lift
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit
end
