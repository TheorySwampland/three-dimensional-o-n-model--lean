module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pool
import Mathlib.Tactic.Linarith

/-! A family of protected graphs with separated supports is again
protected after pooling. The conclusion also keeps the native
units, containment and the chart bound for every marked chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


namespace Model

variable [Fintype J] {M : Model F} {u : I → Atlas.Space} {t : J → Finset I}

def Apart (M : Model F) (u : I → Atlas.Space) (s : ℝ) (t : J → Finset I) :=
  ∀ j k, j ≠ k → ∀ x ∈ t j, ∀ y ∈ t k, 2*(M.radius*s) < dist (u x) (u y)

theorem protect {g : J → Graph} (h : ∀ j, M.Valid u s (t j) (g j))
    (ha : M.Apart u s t) : (pool g).Protected M.guard F.ratio.val := by
  intro i l hil
  obtain ⟨⟨j,i⟩,rfl⟩ := (position g).surjective i
  obtain ⟨⟨k,l⟩,rfl⟩ := (position g).surjective l
  by_cases he : j = k
  · subst k
    simp only [Graph.Separate,Graph.Enclosed,pool_point,pool_final,pool_hole]
    exact (h j).2.1 (show i ≠ l by intro h'; subst l; exact hil rfl)
  left
  obtain ⟨x,hx,hix⟩ := (h j).2.2.2.2 i
  obtain ⟨y,hy,hly⟩ := (h k).2.2.2.2 l
  rw [Graph.Separate,pool_point,pool_point,pool_final,pool_final]
  rw [dist_comm] at hix
  linarith only [hix,hly,ha j k he x hx y hy,dist_triangle (u x) ((g j).point i) (u y),
    dist_triangle ((g j).point i) ((g k).point l) (u y)]

theorem combine {g : J → Graph} (h : ∀ j, M.Valid u s (t j) (g j))
    (ha : M.Apart u s t) {S : Finset I} (hs : ∀ j, t j ⊆ S) :
    M.Valid u s S (pool g) := by
  refine ⟨?_,protect h ha,?_,?_,?_⟩ <;> intro i <;>
    obtain ⟨⟨j,i⟩,rfl⟩ := (position g).surjective i
  · rw [pool_item]
    exact (h j).1 i
  · rw [pool_final,pool_point,pool_pole]
    exact (h j).2.2.1 i
  · rw [pool_item]
    exact (h j).2.2.2.1 i
  obtain ⟨x,hx,hi⟩ := (h j).2.2.2.2 i
  rw [pool_point,pool_final]
  exact ⟨x,hs j hx,hi⟩

end Model


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
