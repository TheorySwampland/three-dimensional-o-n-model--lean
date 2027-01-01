module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Symmetry.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Geometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Every signed coordinate permutation acts on the exact grid.
The pivot, radial center and facet normal are all equivariant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical


open Planar.Recovery.Letter.Restart.Symmetry (Signed point point_linear)



namespace Cell
variable {n : ℕ}

theorem normal_component (u : Cell n) (j : Fin 4) :
    u.face.normal j = if j = u.1 then u.pivot j else 0 := by
  by_cases h : j = u.1
  · subst j
    rw [ite_eq_left rfl,fixed]
    simp [face,Face.normal,EuclideanSpace.single]
    rfl
  simp [face,Face.normal,EuclideanSpace.single,h]

theorem image (π : Rotation) (u : Cell n) :
    ∃ v : Cell n, v.pivot = Atlas.turn π u.pivot ∧
      v.face.normal = Atlas.turn π u.face.normal := by
  let e := (route π).perm
  let a := e.symm u.1
  have ha : e a = u.1 := e.apply_symm_apply _
  have hp (i : Fin 3) : ∃ j : Fin (2*n), tick j = Atlas.turn π u.pivot (a.succAbove i) := by
    have h : e (a.succAbove i) ≠ u.1 := fun he =>
      a.succAbove_ne i (e.injective (he.trans ha.symm))
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq h
    rw [turn_apply]
    change ∃ j, tick j = (route π).sign _ * u.pivot (e _)
    rw [← hk,free,Signed.sign]
    split
    · exact ⟨(u.2.2 k).rev,by rw [tick_rev,neg_one_mul]⟩
    exact ⟨u.2.2 k,by rw [one_mul]⟩
  choose f hf using hp
  let s := if (route π).flip a then !u.2.1 else u.2.1
  let v : Cell n := (a,s,f)
  have hv : v.pivot = Atlas.turn π u.pivot := by
    ext j
    rcases Fin.eq_self_or_eq_succAbove v.1 j with h|⟨k,h⟩
    · subst j
      rw [fixed,turn_apply]
      change (if s then (1:ℝ) else -1) = (route π).sign a * u.pivot (e a)
      rw [ha,fixed]
      cases hs : (route π).flip a <;> cases ht : u.2.1 <;> simp [s,Signed.sign,hs,ht]
    subst j
    rw [free]
    exact hf k
  refine ⟨v,hv,?_⟩
  ext j
  rw [normal_component,hv,turn_apply,turn_apply,normal_component]
  change (if j = a then (route π).sign j * u.pivot (e j) else 0) =
    (route π).sign j * (if e j = u.1 then u.pivot (e j) else 0)
  by_cases hj : j = a
  · rw [ite_eq_left hj,ite_eq_left (hj ▸ ha)]
  rw [ite_eq_right hj,ite_eq_right (fun h => hj (e.eq_symm_apply.mpr h)),mul_zero]

theorem pivot_inj : Function.Injective (Cell.pivot (n := n)) := by
  intro x y h
  by_contra hn
  have hp : 0 < n := by have := (x.2.2 0).isLt; omega
  have he := pivot_apart x y hn
  rw [h,dist_self] at he
  exact (gap_pos hp).not_ge he

def turn (π : Rotation) : Equiv.Perm (Cell n) := by
  let f := fun u : Cell n => (image π u).choose
  have hi : Function.Injective f := by
    intro u v h
    apply pivot_inj
    apply (Atlas.turn π).injective
    exact (image π u).choose_spec.1.symm.trans
      ((congrArg Cell.pivot h).trans (image π v).choose_spec.1)
  exact Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩

theorem pivot_turn (π : Rotation) (u : Cell n) :
    (turn π u).pivot = Atlas.turn π u.pivot := (image π u).choose_spec.1

theorem normal_turn (π : Rotation) (u : Cell n) :
    (turn π u).face.normal = Atlas.turn π u.face.normal := (image π u).choose_spec.2

theorem center_turn (π : Rotation) (u : Cell n) :
    (turn π u).center = Atlas.turn π u.center := by
  rw [center,pivot_turn,LinearIsometryEquiv.norm_map,center,map_smul]

theorem turn_id (u : Cell n) : turn 1 u = u :=
  pivot_inj ((pivot_turn _ _).trans (turn_one _))

theorem turn_comp (π σ : Rotation) (u : Cell n) : turn (π*σ) u = turn π (turn σ u) := by
  apply pivot_inj
  rw [pivot_turn,pivot_turn,pivot_turn,turn_mul]

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
