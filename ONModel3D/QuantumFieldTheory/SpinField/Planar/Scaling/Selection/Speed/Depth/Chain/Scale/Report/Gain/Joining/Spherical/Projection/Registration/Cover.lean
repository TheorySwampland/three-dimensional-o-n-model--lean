module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cover a connected family of sites by equal spherical balls.
Starting from one ball, the part added across each adjacent edge
is bounded by the area of a displaced shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Reference
open Atlas
open Network.Volume (unitVolume unitVolume_pos)
open MeasureTheory Set Metric

namespace Registration

variable {I : Type*} {G : Gas I} {S T : Finset I} {p : I → Space}
    {h r s H L D : ℝ}


def cloud (p : I → Space) (r : ℝ) (T : Finset I) := ⋃ i ∈ T, ball (p i) r

theorem crossing (hc : G.Connected S) (ht : T.Nonempty) (hu : T ⊆ S) (hv : T ≠ S) :
    ∃ i ∈ T, ∃ j ∈ S, j ∉ T ∧ G.clash i j := by
  by_contra! he
  have hm : (S \ T).Nonempty := Finset.sdiff_nonempty.mpr fun h => hv (Subset.antisymm hu h)
  apply hc.2 T (S \ T) ht hm (Finset.union_sdiff_of_subset hu).symm
  intro i hi j hj
  exact he i hi j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2

theorem step (hp : ∀ i, ‖p i‖ = 1) (hz : ∀ i j, G.clash i j → dist (p i) (p j) ≤ h)
    (hr : 0 < r) (hr' : r ≤ 1)
    {i j : I} (hi : i ∈ T) (hij : G.clash i j) :
    area.real (cloud p r (insert j T)) ≤ area.real (cloud p r T) + 48*unitVolume*h*r^2 := by
  have he : cloud p r (insert j T) ⊆ cloud p r T ∪ (ball (p j) r \ ball (p i) r) := by
    intro y hy
    obtain ⟨k,hk,hv⟩ := Set.mem_iUnion₂.mp hy
    rcases Finset.mem_insert.mp hk with rfl|h
    · by_cases hu : y ∈ ball (p i) r
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨i,hi,hu⟩)
      exact Or.inr ⟨hv,hu⟩
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨k,h,hv⟩)
  exact (measureReal_mono he).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (displaced_area (hp j) (hz _ _ (G.symm hij)) hr hr')))

theorem cover (hc : G.Connected S) (hp : ∀ i, ‖p i‖ = 1)
    (hz : ∀ i j, G.clash i j → dist (p i) (p j) ≤ h) (hr : 0 < r) (hr' : r ≤ 1) :
    area.real (cloud p r S) ≤ 8*unitVolume*r^3 + S.card*(48*unitVolume*h*r^2) := by
  obtain ⟨x,hx⟩ := hc.1
  have hh : 0 ≤ h := dist_nonneg.trans (hz x x (G.self _))
  let f (n : ℕ) := 8*unitVolume*r^3 + n*(48*unitVolume*h*r^2)
  have h₁ (k : ℕ) (T : Finset I) (ht : T.Nonempty) (hu : T ⊆ S)
      (hk : S.card ≤ T.card + k) (hm : area.real (cloud p r T) ≤ f T.card) :
      area.real (cloud p r S) ≤ f S.card := by
    induction k generalizing T with
    | zero =>
      have he := Finset.eq_of_subset_of_card_le hu (by simpa using hk)
      rwa [← he]
    | succ k ih =>
      by_cases he : T = S
      · rwa [← he]
      obtain ⟨i,hi,j,hj,hj',hij⟩ := crossing hc ht hu he
      refine ih (insert j T) (Finset.insert_nonempty ..) (Finset.insert_subset hj hu) ?_ ?_
      · rw [Finset.card_insert_of_notMem hj']
        omega
      refine (step hp hz hr hr' hi hij).trans ((add_le_add hm le_rfl).trans_eq ?_)
      rw [Finset.card_insert_of_notMem hj']
      unfold f
      push_cast
      ring
  refine h₁ S.card {x} (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr hx) (by omega) ?_
  have h₀ := unitVolume_pos
  rw [show cloud p r {x} = ball (p x) r by simp [cloud]]
  unfold f
  exact (ball_area (hp x) hr hr').trans (le_add_of_nonneg_right (by positivity))

end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
