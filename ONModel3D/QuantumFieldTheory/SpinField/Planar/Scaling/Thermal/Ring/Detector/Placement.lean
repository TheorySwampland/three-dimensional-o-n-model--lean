module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Placement

/-! Choose the trial walls after fixing the sources. Changing the walls
preserves both actual spin fields, including at initial lattice lengths. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open Critical Filter StatisticalMechanics
open Delete.Single (depth Ready)
open Wall (Geometry small large)
open Thermal.Ring (inner)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P Q : ι → Wall.Pair}
    {B K n : ℕ} {d A : ℝ}

private theorem inner_subset (hB : 8 < B) (hK : 256 ≤ K) (hr : Ready B K n) :
    box (depth B K n true / 2) ⊆ box (small B K n) := by
  have hi := Ring.inner_pos hB hK
  have hm : depth B K n true ≤ ⌊inner B K / (4 * B : ℝ) * n⌋₊ := by
    apply Nat.floor_mono
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_left hi.le (by positivity)
      (by linarith only [Nat.cast_nonneg (α := ℝ) B])
  apply Critical.Cut.box_subset
  unfold small
  unfold Ready at hr
  omega

theorem SourceBounds.place (h : SourceBounds l N P d A) (hn : Tendsto N l atTop)
    (hB : 8 < B) (hK : 256 ≤ K) :
    ∃ Q : ι → Wall.Pair, (∀ i, (Q i).X = (P i).X) ∧ (∀ i, (Q i).Y = (P i).Y) ∧
      ∀ᶠ i in l, Geometry (Q i) B K (N i) := by
  classical
  obtain ⟨M,hm⟩ := h.bound hB hK
  let H (i : ι) := Ring.Fits B K (N i) ∧
    1 ≤ ⌊inner B K / (4 * B : ℝ) * N i⌋₊ ∧ Ready B K (N i) ∧
    Delete.Source.Bound (P i) B K (N i) d M
  have he : ∀ᶠ i in l, H i :=
    (hn.eventually (Ring.eventually_fits hB hK)).and
      ((hn.eventually (Wall.eventually_steps hB hK)).and
        ((hn.eventually (Delete.Single.eventually_ready hB hK)).and hm))
  let Q (i : ι) : Wall.Pair := if hi : H i then
    { (P i) with
      A := box (small B K (N i))
      D := box (large B (N i))
      nested := Wall.nested hB hK hi.1 hi.2.1
      near := hi.2.2.2.near.mono (Finset.coe_subset.mpr (inner_subset hB hK hi.2.2.1))
      far := hi.2.2.2.far.mono (Delete.Placement.far_box hB hi.1) }
    else P i
  refine ⟨Q,fun i => ?_,fun i => ?_,?_⟩
  · unfold Q
    split <;> rfl
  · unfold Q
    split <;> rfl
  · filter_upwards [he] with i hi
    unfold Q
    rw [dite_eq_left hi]
    exact ⟨hB,hK,hi.1,hi.2.1,rfl,rfl⟩

theorem SourceBounds.replace (h : SourceBounds l N P d A)
    (hx : ∀ i, (Q i).X = (P i).X) (hy : ∀ i, (Q i).Y = (P i).Y) :
    SourceBounds l N Q d A where
  positive := h.positive
  test r s hs hr := by
    filter_upwards [h.test r s hs hr] with i hi
    rw [hx,hy]
    exact hi

theorem Separated.replace (h : Separated l B K N P)
    (hs : ∀ i, (Q i).source = (P i).source) :
    Separated l B K N Q := by
  intro e
  obtain ⟨I,⟨H⟩⟩ := h e
  refine ⟨I,⟨⟨H.table,H.plain,H.charged,H.singular,H.first,?_⟩⟩⟩
  intro k a u
  simp_rw [hs]
  exact H.second a u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
