module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Link.Embed
public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Boolean
import Mathlib.Tactic.Ring

/-! Every directed bond of the free chart contributes to the periodized
interaction. Additional bonds across an identified face can only
increase the comparison table. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Link

open Stiffness
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS (correlation)
open Displacement (links)
open Sign (interaction interaction_nonneg)

variable {I : Type} [AddCommGroup I] [Fintype I] [DecidableEq I]
    {β : ℝ} {p : Site →+ I} {Λ : Finset Site} {a g : I → ℝ}

omit [Fintype I] in
private theorem forward (hβ : 0 ≤ β) (ha : 0 ≤ a) (p : Site →+ I)
    (i : I) (u v : ↥Λ) :
    Local.pairs Λ (Frozen.bond β (read p i a)) u v ≤
      ∑ d : Fin 3, (if i + p u + p (Pi.single d 1) = i + p v then β else 0) *
        (a (i + p u) * a (i + p v)) := by
  rw [Stem.pairs_apply]
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases he : u.val + Pi.single d 1 = v.val
  · have he' : i + p u + p (Pi.single d 1) = i + p v := by
      rw [add_assoc,← map_add,he]
    simp only [ite_eq_left he',Frozen.bond,target,read,he]
    exact le_rfl
  rw [ite_eq_right he]
  exact mul_nonneg (by split <;> first | exact hβ | exact le_rfl) (mul_nonneg (ha _) (ha _))

omit [Fintype I] in
theorem links_nonneg (hβ : 0 ≤ β) (ha : 0 ≤ a) (p : Site →+ I) (x y : I) :
    0 ≤ links (interaction β p) a x y :=
  div_nonneg (mul_nonneg (interaction_nonneg hβ p _ _) (mul_nonneg (ha _) (ha _))) zero_le_two

theorem free_le (hβ : 0 ≤ β) (hp : Set.InjOn p (Λ : Set Site)) (ha : 0 ≤ a)
    (hg : 0 ≤ g) (i : I) {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    Stem.freeBox β Λ (read p i a) x y ≤
      correlation (links (interaction β p) a) g (i + p x) (i + p y) := by
  let f (u : ↥Λ) := i + p u
  have hf : Function.Injective f :=
    fun u v he => Subtype.ext (hp u.property v.property (add_left_cancel he))
  have ha' (z) : 0 ≤ read p i a z := ha _
  rw [Stem.freeBox_in β _ hx hy]
  refine correlation_embed hf (Local.pairs_nonneg (Frozen.bond_nonneg hβ ha'))
    (links_nonneg hβ ha p) hg ?_ ⟨x,hx⟩ ⟨y,hy⟩
  intro u v
  refine (add_le_add (forward hβ ha p i u v) (forward hβ ha p i v u)).trans_eq ?_
  rw [links,show ∀ x : ℝ, 2 * (x / 2) = x from fun _ => by ring,
    interaction,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold f
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Link
