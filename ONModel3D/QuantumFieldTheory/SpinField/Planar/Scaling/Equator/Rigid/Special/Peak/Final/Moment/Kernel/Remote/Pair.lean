module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Remote.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reduce the translated core before transferring it across the separation. The mean term vanishes by the scalar centering condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Remote

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)
open Source.Tail
open Source.Tail.Center (Window screen extra)
open Gap.Infinity (reduced reduced_bounded reduced_support reduced_invariant reduced_price reduced_mean)

variable {F : Frame} {f : Point 2 → ℝ} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B C D J K M P R p k w : ℝ}
    {n d : ℕ}
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (siteAt)
variable {c : Point 2} {j : Site} {L : ℝ}
open Separated (Sparse Thin)
open Source.Expansion renaming raw → rawValue
variable {u v δ T U t : ℝ}

theorem zero (hν : IsFreeBoundaryState betaChi F.ν) (h : Observer F R X)
    (hw : IsBoundedObservable (F.weight f)) :
    rawValue F f X = Gap.pairing F.ν X (reduced F.ν (F.weight f)) := by
  have he := Gap.Infinity.pairing_average hν hw h.scalar
  have he' : rawValue F f X = Gap.pairing F.ν (internalAverage (F.weight f)) X := by
    rw [← he]
    simp only [Source.Expansion.raw,Gap.pairing,mul_comm]
  rw [he']
  simp only [Gap.pairing,reduced,Mesh.Grid.centered,mul_sub]
  rw [integral_sub ((h.scalar.bounded.mul hw.internalAverage).integrable F.ν)
    ((h.scalar.bounded.integrable F.ν).mul_const _),integral_mul_const,h.centered,zero_mul,sub_zero]
  exact integral_congr_ae (.of_forall fun _ => mul_comm ..)

structure Core (F : Frame) (f : Point 2 → ℝ) (j : Site)
    (A B C D J K R p : ℝ) : Prop where
  sparse : Sparse F j A B D f
  reference : Kernel.Target F.ν B p J K C
  ratio : 10^6 ≤ J
  level : K*A^C ≤ R
  length : K ≤ exp F.t
  size : A ≤ R/J
  gain : 1 < p
  order : 1 ≤ C
  cost : 1 ≤ K
  apart : R ≤ ‖F.position j‖

variable (h : Observer F R X) (hs : Core F f j A B C D J K R p)
include h hs

theorem separated : 10*((Count.inner (exp F.t) R:ℝ)+Count.inner (exp F.t) R) < ‖j‖ := by
  have hh := mul_le_mul_of_nonneg_right hs.apart (exp_pos F.t).le
  rw [Frame.position_norm,div_mul_cancel₀ _ (exp_pos F.t).ne'] at hh
  linarith only [hh,h.room.inner.2.1,h.room.large]

theorem core (hc : Gap.Compact.ProductControl F.ν T) :
    |rawValue F (F.removed (R/J) j f) X| ≤
      T^2*(prediction X (Count.inner (exp F.t) R)*(K*A^C*R^(-p)*F.mass f)) := by
  have hv := hs.sparse
  have hρ := hv.smooth.1
  have hf := Joint.source hv.source F j
  have e : Center.Window F (R/J) := ⟨h.room.length,hv.amp.trans hs.size,h.room.smooth⟩
  have hn : Center.screen F (R/J) ≤ Count.inner (exp F.t) R := by
    have hu := div_le_div_of_nonneg_left (zero_le_one.trans h.room.scale)
      (by norm_num : (0:ℝ) < 10^6) hs.ratio
    apply (Nat.cast_le (α := ℝ)).mp
    linarith only [e.screen_range.2,h.room.inner.2.2,
      mul_le_mul_of_nonneg_right hu (exp_pos F.t).le,h.room.large]
  have ht : Band.Thin A (Joint.pull F j f) := by
    intro y
    simpa only [Joint.pull,add_sub_cancel_right] using hv.thin (y+F.position j)
  have hh := hs.reference F rfl h.room.smooth hs.length _ hf A hv.amp ht R hs.level
  have hg := hv.source.removed F (R/J) j
  have hy := hf.removed F (R/J) 0
  have hb := Frame.covered_weight hρ hy.toCompactSource
  have hm : F.mass (F.removed (R/J) 0 (Joint.pull F j f)) ≤ F.mass f := by
    refine le_trans ?_ (Frame.mass_mono hv.free hρ hg.toCompactSource hv.source.toCompactSource
      hg.nonneg (show F.removed (R/J) j f ≤ f from fun y =>
        mul_le_of_le_one_right (hv.source.nonneg y) (Insertion.cut_mem _ _).2))
    rw [Frame.mass,Frame.mass,Joint.move_weight F j]
    exact (Displacement.shift_mean hv.free hb.1 j).symm.le
  have hi := reduced_support F.ν (dependsOn_box_mono ((Nat.sub_le _ 1).trans hn)
    ((e.compact (Joint.pull F j f)).weight_support hρ hy.integrable))
  have hw := Frame.covered_weight hρ hg.toCompactSource
  have hK := zero_lt_one.trans_le hs.cost
  have hA := zero_lt_one.trans_le hv.amp
  have hr := zero_lt_one.trans_le h.room.scale
  rw [zero hv.free h hw,Joint.move_weight,Joint.move_reduced hv.free hb]
  exact Gap.Infinity.two_box hc (le_trans (by norm_num) h.large) (separated h hs)
    h.scalar.bounded (reduced_bounded F.ν hb) h.support hi le_rfl
    (hh.trans (mul_le_mul_of_nonneg_left hm (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Remote
end
