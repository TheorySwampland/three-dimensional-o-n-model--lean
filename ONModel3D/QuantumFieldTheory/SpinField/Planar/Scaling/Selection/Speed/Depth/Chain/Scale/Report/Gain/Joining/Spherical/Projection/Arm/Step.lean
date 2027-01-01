module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Transfer
import Mathlib.Tactic.Positivity

/-! A registered spherical arm acts on normal measures by a weighted
Borel pushforward. Its compensation is the same power of the
Laurent radius as for the ordinary local arm. -/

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


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Arm

variable {v w : Space} {a : Spacing} {g : Graph}

variable {M : Model F} {τ : ℝ} {u : I → Space} {q : J → Space} {x : I} {y : J}

structure Conditions (M : Model F) (τ : ℝ) : Prop where
  pos : 0 < τ
  price : τ*M.mark ≤ exp (-4)
  cost : 1 ≤ M.cost
  small : M.loss * width F M.radius ≤ 1

structure Step (M : Model F) (w v : Space) (s r : ℝ) (a : Spacing) (n : ℕ) where
  view : Anchor w
  pos : 0 < s
  long : r = F.ratio.val^(n+1)*s
  tuned : ∃ j : ℤ, a.val = F.period^j
  above : s < view.factor*a.val
  hole : M.radius*s < view.factor*(a.val/M.guard)
  internal : ∀ k, n = k+1 → M.guard*(view.factor*(a.val*F.ratio.val^k)) ≤ 1
  old : dist w v + M.radius*s ≤ M.radius*r
  new : ∀ k, n = k+1 → dist w v + M.guard*(view.factor*(a.val*F.ratio.val^k)) ≤ M.radius*r

variable (c : Conditions M τ) (h : Step M (u x) (q y) s r a n)

def target (z : M.Label u s {x}) : M.Label q r {y} :=
  ⟨grow (u x) h.view a n z.val,
    valid z.property h.view h.tuned n h.hole h.internal h.old h.new⟩

theorem measurable_target : Measurable (target h) :=
  ((measurable_grow (a := a) (n := n) _ h.view).comp measurable_subtypeVal).subtype_mk

def ratio (τ : ℝ) (z : M.Label u s {x}) :=
  τ^(n+1)*M.price r (target h z).val / M.price s z.val

theorem measurable_ratio : Measurable (ratio h τ) :=
  ((((M.measurable_price r).comp (measurable_subtypeVal.comp (measurable_target h))).const_mul _).div
    ((M.measurable_price s).comp measurable_subtypeVal))

include c in
theorem ratio_bound (z : M.Label u s {x}) : |ratio h τ z| ≤ budget M τ n := by
  rw [ratio,abs_of_pos (div_pos (mul_pos (pow_pos c.pos _) (M.price_pos _ _))
    (M.price_pos _ _)),div_le_iff₀ (M.price_pos _ _)]
  refine decay h.view n h.above ?_ h.pos h.long c.cost c.small c.pos c.price
  intro i
  obtain ⟨j,hj,he⟩ := M.location z i
  rwa [mem_singleton.mp hj] at he

def advance : M.support u s {x} →L[ℝ] M.support q r {y} :=
  N.push (target h) (ratio h τ) (measurable_target h) (measurable_ratio h)
    (budget_pos M c.pos n).le (ratio_bound c h)

theorem bound : ‖advance c h‖ ≤ budget M τ n := N.norm_push_le _ _ _ _ _ _

theorem advance_atom (z : M.Label u s {x}) :
    advance c h (M.atom z) = τ^(n+1) • M.atom (target h z) := by
  rw [advance,Model.atom,Model.atom,map_smul,N.push_dirac,smul_smul,smul_smul,ratio,
    mul_div_cancel₀ _ (M.price_pos _ _).ne']

end Arm


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
