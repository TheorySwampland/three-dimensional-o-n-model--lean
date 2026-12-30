module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Box

/-! On each finite thermal layer purity turns the padded room fee into
an upper bound for all smaller interior probes and bounded exteriors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room

open Set UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Equator.Loop.Time
open Equator
open Equator.Arm.Slot.Step.Jump
open Lower.Room (reading_mono bar_top below_top)
open Light (reading)

variable (β : Length.Band)

theorem price_read (n : ℕ) {A C X : Finset Sweep.Site} (ha : A ⊆ Equator.Plane.layer n)
    (hx : X ⊆ Equator.Plane.layer n) (hd : Disjoint A X) :
    Arm.Opening.Finite.fee (record β n ∅) A C X =
      reading (record β n ∅) A C (Equator.Plane.layer n \ (A ∪ X)) := by
  have hp : PureOn (record β n ∅) (Equator.Plane.layer n) := by
    simpa using (record_law β n).pure ∅ (Finset.empty_subset _)
  have hi : record β n ∅ (A ∪ (Equator.Plane.layer n \ (A ∪ X))) = record β n ∅ X :=
    hp _ _ (by grind [Finset.disjoint_left]) (by ext; grind)
  have hj : record β n ∅ (Equator.Plane.layer n \ (A ∪ X)) = record β n ∅ (A ∪ X) :=
    hp _ _ (by grind [Finset.disjoint_left]) (by ext; grind)
  rw [Arm.Opening.Finite.fee,Light.reading,hi,hj]
  ring

variable {X A C B G : Finset Sweep.Site}

theorem reading_fee {n : ℕ}
    (ha : A ⊆ Equator.Plane.layer n) (hg : G ⊆ Equator.Plane.layer n)
    (hc : C ⊆ Equator.Plane.layer n) (hb : B ⊆ Equator.Plane.layer n)
    (hx : X ⊆ A) (hd : Disjoint A G)
    (hC : Disjoint C (A ∪ G)) (hB : Disjoint B (A ∪ G)) :
    reading (record β n ∅) X C B ≤ Arm.Opening.Finite.fee (record β n ∅) A C G := by
  rw [price_read β n ha hg hd]
  exact reading_mono ((record_law β n).submodular ∅ (Finset.empty_subset _)) hx
    (Finset.subset_sdiff.mpr ⟨hc,hC⟩) (Finset.subset_sdiff.mpr ⟨hb,hB⟩)
    (disjoint_sdiff_self_right.mono_left Finset.subset_union_left)

variable {w W H h : ℝ}

theorem read_le {X B : Set ℂ} (hw : w ≤ W) (hh : h ≤ H) (ω : Circle × ℂ)
    (hB : Sweep.Window B) (hx : X ⊆ Flat.bar w h) (hd : Disjoint B (Flat.top W H))
    {n : ℕ} (ha : sites ω (Flat.bar w h) ⊆ Equator.Plane.layer n)
    (hc : sites ω (Flat.bottom W H) ⊆ Equator.Plane.layer n)
    (hg : sites ω (Flat.top W H \ Flat.bar w h) ⊆ Equator.Plane.layer n)
    (hb : sites ω B ⊆ Equator.Plane.layer n) :
    Light.reading (record β n ∅) (sites ω X) (sites ω (Flat.bottom W H)) (sites ω B) ≤
      Arm.Opening.Finite.fee (record β n ∅) (sites ω (Flat.bar w h))
        (sites ω (Flat.bottom W H)) (sites ω (Flat.top W H \ Flat.bar w h)) := by
  have he : sites ω (Flat.bar w h) ∪ sites ω (Flat.top W H \ Flat.bar w h) ⊆
      sites ω (Flat.top W H) :=
    Finset.union_subset (sites_mono (Flat.window_top ..).bounded (bar_top hw hh) _)
      (sites_mono (Flat.window_top ..).bounded sdiff_subset _)
  refine reading_fee β ha hg hc hb (sites_mono (Flat.window_bar ..).bounded hx ω)
    (sites_disjoint (Flat.window_bar ..) ((Flat.window_top ..).sdiff (Flat.window_bar ..))
      disjoint_sdiff_self_right ω) ?_ ?_
  · exact (sites_disjoint (Flat.window_bottom ..) (Flat.window_top ..) (below_top W H) ω).mono_right he
  · exact (sites_disjoint hB (Flat.window_top ..) hd ω).mono_right he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room
end
