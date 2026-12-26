module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Close
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Value
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Bound.Basic

/-! Permuting the centers transports each nearby occurrence with its
own center. The point reading is permutation invariant already on each
canonical grid, before any collision limit is taken. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Spatial (index)

variable {ν : State} {z : UnitFn} {δ c : ℝ} {P X Y X' Y' : List (Point 2)}

theorem Close.perm (hc : Close δ P X) (hp : X.Perm Y) :
    ∃ Q, P.Perm Q ∧ Close δ Q Y := by
  change Relation.Comp List.Perm (List.Forall₂ (fun p x : Point 2 => dist p x < δ)) P Y
  rw [← List.forall₂_comp_perm_eq_perm_comp_forall₂]
  exact ⟨_,hc,hp⟩

private theorem canonical_site (ν : State) (z : UnitFn) (n : ℕ) (P N : List (Point 2)) :
    Spot.canonical ν z P.get N.get n = site ν z n (P.map (index n)) (N.map (index n)) := by
  have he : index n ∘ Sum.elim P.get N.get =
      Sum.elim (index n ∘ P.get) (index n ∘ N.get) := by
    funext i
    cases i <;> rfl
  rw [Spot.canonical, Spot.read, Spot.signs, he, Spot.value_sum, ← List.map_ofFn,
    ← List.map_ofFn, List.ofFn_get, List.ofFn_get, site, List.length_map, List.length_map]
  rfl

theorem spot_perm (ν : State) (z : UnitFn) (hp : X.Perm X') (hn : Y.Perm Y') :
    Spot.list ν z X Y = Spot.list ν z X' Y' := by
  unfold Spot.list Spot.kernel
  apply congrArg (limUnder atTop)
  funext n
  rw [canonical_site, canonical_site]
  exact site_perm ν z n (hp.map _) (hn.map _)

theorem Readout.perm (hr : Readout ν z X Y c) (hp : X.Perm X') (hn : Y.Perm Y') :
    Readout ν z X' Y' c := by
  intro ε hε
  obtain ⟨r,hr',he⟩ := hr ε hε
  refine ⟨r,hr',fun P N hi hP hN => ?_⟩
  obtain ⟨Q,hq,hQ⟩ := hP.perm hp.symm
  obtain ⟨M,hm,hM⟩ := hN.perm hn.symm
  rw [spot_perm ν z hq hm]
  exact he Q M ((hq.append hm).nodup_iff.mp hi) hQ hM

theorem Resolved.perm (hr : Resolved ν z X Y) (hp : X.Perm X') (hn : Y.Perm Y') :
    Resolved ν z X' Y' := by
  rw [Resolved, ← joint_perm ν z hp hn]
  exact Readout.perm hr hp hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
