module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Cover
import ONModel3D.StatisticalMechanics.Stiffness.Strip.Cover

/-! The near blocks have bounded overlap independently of the
ratio of the two radii. That ratio only controls the fraction of
pairs sampled in each rectangle. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Grid

open StatisticalMechanics.PhaseDiagram
open Jump (tile mem_tile)
open scoped Classical

variable {r t M : ℕ} {z : Site}

theorem overlap (hr : 1 ≤ r) (j : Site → Site) (i : Site) :
    ((((tile t z).image fun x => tile r (center r z (j x))).filter
      fun B => i ∈ B).card:ℝ) ≤ 729 := by
  let T := ((tile t z).image j).filter fun a => i ∈ tile r (center r z a)
  have hu : (((tile t z).image fun x => tile r (center r z (j x))).filter
      fun B => i ∈ B) ⊆ T.image (fun a => tile r (center r z a)) := by
    intro B hB
    obtain ⟨hb,hi⟩ := Finset.mem_filter.mp hB
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨j x, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem j hx,hi⟩,rfl⟩
  refine (Nat.cast_le.mpr ((Finset.card_le_card hu).trans Finset.card_image_le)).trans ?_
  refine StatisticalMechanics.Stiffness.Strip.tile_count T
    (show 1 ≤ 3*r by omega) (i-z) fun a ha k => ?_
  have h := (Pressure.box_mem_iff ..).mp (mem_tile.mp (Finset.mem_filter.mp ha).2) k
  simp only [center, Pi.sub_apply, ← sub_sub] at h ⊢
  exact (abs_le.mpr h).trans (by omega)

set_option maxHeartbeats 600000 in
theorem layout (ht : 1 ≤ t) (hr : 1 ≤ r) (hd : r ∣ t) (hu : t ≤ M*r) (z : Site) :
    ∃ W : Window (tile t z) (2*(M:ℝ)^3),
      (∀ i ∈ tile t z, i ∈ W.near i) ∧ W.Overlap 729 ∧
      (∀ i ∈ tile t z, ∃ c, W.near i = tile r c) ∧
      ∀ i ∈ tile t z, ∀ w ∈ W.far i, w-i ∉ box t := by
  choose! j hj hs using fun i (hi : i ∈ tile t z) => locate ht hd hi
  have he (i : Site) : (remote t z i).Nonempty := by
    have h := half ht z i
    have hp : (tile t z).Nonempty := ⟨z,mem_tile.mpr (by rw [sub_self, Pressure.box_mem_iff]; simp)⟩
    have := hp.card_pos
    exact Finset.card_pos.mp (by omega)
  have hcard (i : Site) : ((tile t z).card:ℝ)^2 ≤
      2*(M:ℝ)^3 * (((tile r (center r z (j i))).card:ℝ) * (remote t z i).card) := by
    have h₁ := scale ht hu z (center r z (j i))
    have h₂ := half ht z i
    rw [sq]
    norm_cast
    refine (Nat.mul_le_mul h₁ h₂).trans_eq ?_
    ring
  refine ⟨⟨fun i => tile r (center r z (j i)), remote t z, hs,
    fun _ _ => Finset.filter_subset .., fun i hi => ⟨i,hj i hi⟩, fun i _ => he i,
    fun i _ => hcard i⟩,hj,?_,fun _ _ => ⟨_,rfl⟩,
    fun _ _ _ hw => (Finset.mem_filter.mp hw).2⟩
  intro i _
  convert overlap (t := t) (z := z) hr j i using 1
  congr!

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Grid
