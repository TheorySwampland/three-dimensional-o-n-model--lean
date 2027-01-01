module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Pass
import Mathlib.Tactic.Linarith

/-! The walls of an item are wholly inside the marked sphere, wholly disjoint, or on its enclosing path. This decides the freshness and outside conditions for every wall at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route

open Finset
open scoped Classical
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Network.Flow (Sphere Item Family Within)
open Network.Flow.Mark (Leg)
open Network.Flow.Mark.Book (sphere)
open Network.Flow.Room (Ratio Inside Outside Encloses)

variable {E J κ : Type} [CommRing E] [CommRing J] [Module J E] [Fintype κ]
    {A : ℝ} {B : Spacing} {q g : Sphere} {k : Bool} {i : Item}
    {n m : ℕ} {O : Family} {a : Fin O.1}
    (t : Sphere → Template E J κ) (ℓ : Leg → E) (y : Point 2)

open Network.Flow.Room (radial_pos triangle)
open Network.Flow (radius_flip)

theorem mark_bounds (hB : 1 ≤ B.val) (hj : m < i.marks) :
    i.first ≤ (i.sphere B m).2.val ∧ (i.sphere B m).2.val ≤ i.last B.val := by
  refine ⟨le_mul_of_one_le_right i.first_pos.le (one_le_pow₀ hB),?_⟩
  rcases i with i|⟨z,r,n⟩
  · exact False.elim (Nat.not_lt_zero m hj)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.le_of_lt_succ hj)) r.property.le

theorem above_path [IsScalarTower J E E] (h : Ratio A B.val) (hi : Encloses A g i) (k : Bool) :
    Path J g k (rule t ℓ B y i) := by
  refine rule_path t ℓ y (fun j hj => ?_) k
  have he := ((le_add_of_nonneg_left (radial_pos i.center g.1)).trans_lt hi).trans_le
    (i.hole_le h.one)
  have hr := ((le_mul_of_one_le_left g.2.property.le h.one).trans_lt he).trans_le
    (mark_bounds h.large.le hj).1
  exact fun hh => hr.ne (congrArg (fun s : Sphere => s.2.val) hh)

theorem under (h : Ratio A B.val) (hi : Inside A B.val g i)
    {x : (Branch E Sphere)} (hx : Quiet g (!hit y g) x) :
    Quiet g (!hit y g) (rule t ℓ B y i x) := by
  refine rule_quiet t ℓ y hx fun j hj => ?_
  have ht := hi.small h
  have hv := (mark_bounds h.large.le hj).2
  have hs := radial_pos i.center g.1
  have hr : (i.sphere B j).2.val < g.2.val := by linarith only [ht,hv,hs]
  refine ⟨fun he => hr.ne (congrArg (fun s : Sphere => s.2.val) he.symm),fun hk => ?_⟩
  have hm : g.2.val ≤ radius (y-g.1) := by
    by_contra! hn
    simp [hit,hn] at hk
  change (i.sphere B j).2.val ≤ radius (y-i.center)
  linarith only [triangle y i.center g.1,ht,hv,hm]

theorem beside (h : Ratio A B.val) (hi : Outside A B.val g i) (hn : ¬ Encloses A g i)
    {x : (Branch E Sphere)} (hx : Quiet g (hit y g) x) :
    Quiet g (hit y g) (rule t ℓ B y i x) := by
  refine rule_quiet t ℓ y hx fun j hj => ?_
  have ha := hi.resolve_right hn
  have hr := le_mul_of_one_le_left g.2.property.le h.one
  have hv := (mark_bounds h.large.le hj).2.trans
    (le_mul_of_one_le_left (i.last_pos h.large.le).le h.one)
  refine ⟨fun he => ?_,fun hk => ?_⟩
  · have hc : g.1 = i.center := congrArg Prod.fst he
    rw [hc,Network.Flow.Room.radial_zero] at ha
    exact ha.not_ge (add_nonneg (mul_pos h.pos g.2.property).le
      (mul_pos h.pos (i.last_pos h.large.le)).le)
  have hm : radius (y-g.1) < g.2.val := of_decide_eq_true hk
  change (i.sphere B j).2.val ≤ radius (y-i.center)
  linarith only [triangle i.center y g.1,radius_flip i.center y,ha,hv,hm,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
