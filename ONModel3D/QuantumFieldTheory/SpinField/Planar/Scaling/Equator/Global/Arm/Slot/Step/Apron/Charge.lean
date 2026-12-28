module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Tail
import Mathlib.Tactic.Linarith

/-! # Paying for a local addition by a graph band

The large conditioning region may vary away from the frame.
Within the frame it must include the lower part and miss the
upper part and the new observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Apron

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

variable {N L a c u : ℝ} {J Y : Set ℂ}

variable {X U : Set ℂ} {F : Frame}

theorem frame_le (hs : Submodular S) (he : ExteriorMonotone S)
    (hx : Sweep.Window X) (hj : Sweep.Window J) (hy : Sweep.Window Y)
    (hf : Measurable F.graph)
    (hX : X ⊆ F.band) (hJ : F.lower ⊆ J) (hK : Disjoint F.upper J)
    (hD : Disjoint X J) (hY : Disjoint Y F.zone) :
    charge S X J Y ≤ F.reading S := by
  let G := F.zone \ (J ∪ X)
  have hg := F.window_zone.sdiff (hj.union hx)
  have hxz : X ⊆ F.zone := hX.trans inter_subset_left
  have hd : Disjoint X G := disjoint_left.mpr fun _ h h' => h'.2 (Or.inr h)
  have hc : Disjoint J G := disjoint_left.mpr fun _ h h' => h'.2 (Or.inl h)
  have hb : Disjoint F.band F.upper := disjoint_left.mpr fun _ h h' => h'.2 h
  have ha : Disjoint (J ∪ Y) (X ∪ G) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨hD.symm,hc⟩,hY.mono_right (union_subset hxz sdiff_subset)⟩
  refine (Buffer.upper hs he hx hj hg hj hy (Subset.refl _) hd ha).trans
    (compare hs he hx (F.window_band hf) hj hg (F.window_lower hf) (F.window_upper hf)
      hD hd hc (disjoint_left.mpr fun _ h h' => h'.2 h) hb hX ?_ hJ ?_)
  · intro z hz
    by_cases h : z ∈ J ∪ X
    · exact Or.inl (Or.symm h)
    exact Or.inr ⟨hz.1,h⟩
  intro z hz
  exact ⟨hz.1.1,fun h => h.elim (disjoint_left.mp hK hz)
    (disjoint_left.mp (hb.mono_left hX).symm hz)⟩

theorem enlarge (hs : Submodular S) (hx : Sweep.Window X) (hu : Sweep.Window U)
    (hj : Sweep.Window J) (hy : Sweep.Window Y)
    (hx' : X ⊆ U) (hd : Disjoint U Y) :
    charge S X J Y ≤ charge S U J Y := by
  have h := chain_left S hx hu hj hy
  rw [union_eq_right.mpr hx'] at h
  exact (le_add_of_nonneg_right (charge_nonneg hs hu hy hd)).trans_eq h.symm

theorem charge_area (hb : SiteBound S b) (hx : Sweep.Window X) (hj : Sweep.Window J)
    (hy : Sweep.Window Y) : charge S X J Y ≤ 2 * volume.real X * b := by
  have h₁ := (abs_le.mp (increment hb hx hj)).2
  have h₂ := (abs_le.mp (increment hb hx (hj.union hy))).1
  rw [charge_eq S hx hj hy,union_assoc]
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Apron
end
