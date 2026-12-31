module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Terminal
import Mathlib.Tactic.Linarith

/-! On the moving side the tangential coordinate is negative. The
condition agrees with a single circular arc there and has a fixed
lower support on the opposite side. Fill the rim where the initial
condition and the prescribed exterior both allow it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Biarc Wing
open Strong.Hinge (arc arc_open continuous_score)
open Pivot.Tent (score_order)
open scoped RealInnerProductSpace

def profile (f : Frame) (s : ℝ) := arc f (-8) ∪ (gate f 0 ∩ arc f s)

def base (f : Frame) (R a c : ℝ) := arc f c ∩ (f.outside R ∪ profile f a)

def region (f : Frame) (R a c s : ℝ) :=
  (f.disk R ∩ profile f s) ∪ base f R a c

def probe (f : Frame) (R : ℝ) :=
  f.disk R ∩ ({z | 0 < coord f (stereo z)} ∩
    (arc f 8 ∩ {z | f.score (-8) (stereo z) < 0}))

variable {f : Frame} {a b c R l s t : ℝ} {z : ℂ}

theorem profile_open (f : Frame) (s : ℝ) : IsOpen (profile f s) :=
  (arc_open _ _).union ((gate_open _ _).inter (arc_open _ _))

theorem region_open (f : Frame) (R a c s : ℝ) : IsOpen (region f R a c s) :=
  ((f.disk_open _).inter (profile_open _ _)).union
    ((arc_open _ _).inter ((f.outside_open _).union (profile_open _ _)))

theorem probe_open (f : Frame) (R : ℝ) : IsOpen (probe f R) :=
  (f.disk_open _).inter ((isOpen_lt continuous_const
    (continuous_const.inner stereo_continuous)).inter
    ((arc_open _ _).inter (isOpen_lt (continuous_score _ _) continuous_const)))

theorem profile_mono (hs : s ≤ t) : profile f s ⊆ profile f t :=
  union_subset_union (Set.Subset.refl _) (inter_subset_inter_right _
    (fun z hz => lt_of_lt_of_le hz (score_order f hs (stereo_unit z))))

theorem region_mono (f : Frame) (R a c : ℝ) : Monotone (region f R a c) :=
  fun _ _ h => union_subset_union (inter_subset_inter_right _ (profile_mono h)) (Set.Subset.refl _)

theorem region_inside (hs : a ≤ s) (hz : z ∈ f.disk R) :
    z ∈ region f R a c s ↔ z ∈ profile f s := by
  refine ⟨?_,fun h => .inl ⟨hz,h⟩⟩
  rintro (h|h)
  · exact h.2
  exact profile_mono hs (h.2.resolve_left (fun hi => (show ‖stereo z-f.base‖ < R from hz).not_ge
    (le_of_lt hi)))

theorem region_gate (ha : -8 ≤ a) (hs : a ≤ s) (hz : z ∈ f.disk R) (hg : z ∈ gate f 0) :
    z ∈ region f R a c s ↔ 0 < f.score s (stereo z) := by
  rw [region_inside hs hz]
  exact ⟨fun h => h.elim (fun hh => lt_of_lt_of_le hh
    (score_order f (ha.trans hs) (stereo_unit z))) And.right,fun h => .inr ⟨hg,h⟩⟩

theorem region_diff (hz : z ∈ region f R a c t) (hn : z ∉ region f R a c s) :
    z ∈ f.disk R ∧ z ∈ gate f 0 := by
  obtain ⟨hd,hp⟩ := hz.resolve_right (fun hi => hn (.inr hi))
  exact ⟨hd,(hp.resolve_left (fun hh => hn (.inl ⟨hd,.inl hh⟩))).1⟩

theorem probe_disjoint (f : Frame) (R : ℝ) : Disjoint (probe f R) (gate f 0) :=
  disjoint_left.mpr fun _ hz hx => (show 0 < coord f _ from hz.2.1).not_ge (le_of_lt hx)

theorem region_disjoint (hs : a ≤ s) : Disjoint (region f R a c s) (probe f R) := by
  refine disjoint_left.mpr fun z hz hp => ?_
  have hh := (region_inside hs hp.1).mp hz
  exact disjoint_left.mp (probe_disjoint _ _) hp
    (hh.resolve_left (fun h => (show f.score (-8) (stereo z) < 0 from hp.2.2.2).not_ge
      (le_of_lt h))).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
