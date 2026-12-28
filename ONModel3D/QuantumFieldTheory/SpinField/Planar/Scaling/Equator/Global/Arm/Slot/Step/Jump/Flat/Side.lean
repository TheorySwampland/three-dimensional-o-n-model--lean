module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Margin

/-! # Partition of the second test at the original zero height

The two groups from the shorter frame are assigned to the
lower and upper buffers of the longer frame. Both partitions are
exact before taking the average over the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u : ℝ} {F : Frame} {g : ℝ → ℝ}

def below (F : Frame) (c : ℝ) := (relay F c).flatBand ∩ {z | F.y z < 0}

def above (F : Frame) (c : ℝ) := (relay F c).flatBand ∩ {z | 0 ≤ F.y z}

theorem window_below (F : Frame) (c : ℝ) : Sweep.Window (below F c) :=
  ⟨(relay F c).window_flatBand.measurable.inter
    (isOpen_lt F.continuous_y continuous_const).measurableSet,
    (relay F c).window_flatBand.bounded.subset inter_subset_left⟩

theorem window_above (F : Frame) (c : ℝ) : Sweep.Window (above F c) :=
  ⟨(relay F c).window_flatBand.measurable.inter
    (isClosed_le continuous_const F.continuous_y).measurableSet,
    (relay F c).window_flatBand.bounded.subset inter_subset_left⟩

theorem below_above (F : Frame) (c : ℝ) : Disjoint (below F c) (above F c) :=
  disjoint_left.mpr fun z hu hv => (show F.y z < 0 from hu.2).not_ge hv.2

theorem relay_split (F : Frame) (c : ℝ) : (relay F c).flatBand = below F c ∪ above F c := by
  refine Subset.antisymm ?_ (union_subset inter_subset_left inter_subset_left)
  intro z hz
  exact (lt_or_ge (F.y z) 0).imp (fun h => ⟨hz,h⟩) (fun h => ⟨hz,h⟩)

theorem partition (F : Frame) : F.zone ⊆ F.band ∪ F.lower ∪ F.upper := by
  intro z hz
  by_cases hn : z ∈ F.band
  · exact Or.inl (Or.inl hn)
  rcases lt_or_ge (F.y z) (F.graph (F.x z)) with ht|ht
  · exact Or.inl (Or.inr ⟨⟨hz,ht⟩,hn⟩)
  exact Or.inr ⟨⟨hz,ht⟩,hn⟩

theorem covered (h : Test F) (hc : |c| ≤ 4*F.e) :
    (relay F c).flatBand ⊆ F.lower ∪ F.upper := by
  intro z hz
  rcases partition F (relay_zone h hc hz.1) with (ht|ht)|ht
  · exact (disjoint_left.mp (relay_outside F c) hz.1 ht).elim
  · exact Or.inl ht
  exact Or.inr ht

theorem main_lower (h : Test F) (hc : |c| ≤ 4*F.e)
    (hg : ∀ x, F.graph x = if x < 2*F.R/3 then 0 else c) :
    (broad F).flatLower ⊆ (F.lower \ (relay F c).flatBand) ∪ below F c := by
  rintro z ⟨⟨hz,hy⟩,hn⟩
  by_cases hq : z ∈ (relay F c).flatBand
  · exact Or.inr ⟨hq,hy⟩
  exact Or.inl ⟨⟨⟨broad_zone F hz,(threshold h hc hg hz hn hq).mp hy⟩,
    fun hx => hn (broad_covers h hx)⟩,hq⟩

theorem main_upper (h : Test F) (hc : |c| ≤ 4*F.e)
    (hg : ∀ x, F.graph x = if x < 2*F.R/3 then 0 else c) :
    (broad F).flatUpper ⊆ (F.upper \ (relay F c).flatBand) ∪ above F c := by
  rintro z ⟨⟨hz,hy⟩,hn⟩
  by_cases hq : z ∈ (relay F c).flatBand
  · exact Or.inr ⟨hq,hy⟩
  exact Or.inl ⟨⟨⟨broad_zone F hz,
    le_of_not_gt fun ht => (not_lt_of_ge (show 0 ≤ F.y z from hy))
      ((threshold h hc hg hz hn hq).mpr ht)⟩,fun hx => hn (broad_covers h hx)⟩,hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat
end
