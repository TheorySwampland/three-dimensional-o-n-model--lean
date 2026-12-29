module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Port.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Cut.Two
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Box

/-! The two local rooms give disjoint readings. Their positions are
fixed before sampling the common plane lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

namespace Port

variable {A C T : Set ℂ} {s q : ℝ} (u v : Port s A C T)

def record (q : ℝ) (ω : Circle × ℂ) (K : Finset Sweep.Site) :=
  K ∩ sites ω (u.lip q)

theorem record_le (q : ℝ) (ω : Circle × ℂ) (K : Finset Sweep.Site) :
    u.record q ω K ⊆ K := Finset.inter_subset_left

theorem record_disjoint (hs : 0 < s) (hu : q ≤ 1/8000)
    (hd : 6*ρ*s ≤ ‖u.p-v.p‖) (ω : Circle × ℂ) (K : Finset Sweep.Site) :
    Disjoint (u.record q ω K) (v.record q ω K) := by
  have h : Disjoint (u.lip q) (v.lip q) :=
    (u.apart v hs hu hd).mono (subset_union_left.trans subset_union_left)
      (subset_union_left.trans subset_union_left)
  exact (sites_disjoint (u.window_lip q) (v.window_lip q) h ω).mono
    Finset.inter_subset_right Finset.inter_subset_right

theorem cap (hs : 0 < s) (hu : q ≤ 1/8000)
    (hd : 6*ρ*s ≤ ‖u.p-v.p‖) (ha : Sweep.Window A) (hc : Sweep.Window C)
    (ht : Sweep.Window T) (ω : Circle × ℂ) (K : Finset Sweep.Site) :
    ∀ᶠ n in atTop, Cut.Cap (Plane.layer n) (sites ω A) (sites ω C) (sites ω T)
      (u.record q ω K) (v.record q ω K) (sites ω (u.lip q))
      (sites ω (u.high q)) (sites ω u.low) := by
  have hp := u.window_lip q
  have hh := u.window_high q
  have hb := u.window_low
  have haa := sites_disjoint ha ((hp.union hh).union hb) (u.clear hs hu) ω
  rw [sites_union (hp.union hh).bounded hb.bounded,sites_union hp.bounded hh.bounded] at haa
  have hlow := sites_disjoint (hc.union ht) hb (u.lower hs) ω
  rw [sites_union hc.bounded ht.bounded] at hlow
  have hclean : Disjoint (u.high q) (v.lip q) :=
    (u.apart v hs hu hd).mono (subset_union_right.trans subset_union_left)
      (subset_union_left.trans subset_union_left)
  have hkeep := sites_disjoint hp hh (Chart.lip_high ..) ω
  filter_upwards [Plane.Limit.eventually_layer
    (sites ω (u.lip q) ∪ sites ω (u.high q) ∪ sites ω u.low)] with n hn
  exact ⟨hn,hkeep,sites_disjoint hp hb (Chart.lip_low ..) ω,
    sites_disjoint hh hb (Chart.high_low ..) ω,haa,Finset.inter_subset_right,hlow,
    Finset.subset_sdiff.mpr ⟨sites_mono hc.bounded (u.upper hs hu) ω,
      Finset.disjoint_union_right.mpr ⟨hkeep.symm.mono_right Finset.inter_subset_right,
        (sites_disjoint hh (v.window_lip q) hclean ω).mono_right Finset.inter_subset_right⟩⟩⟩

end Port

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end
