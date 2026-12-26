module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Series

/-! Separate the terminal arrows from the arrows of the independent increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain

open Finset MeasureTheory PhaseDiagram
open Leaf (Side corner)
open Five.Angular (Flow)
open Large.Plane (tablePartition)
open scoped Classical

variable {V E : Type} {m : ℕ}

abbrev Step (E : Type) (m : ℕ) := Side E × Fin m

def join (E : Type) (m : ℕ) : Flow (Side E) × Flow (Step E m) ≃ Flow (Bond E m) where
  toFun p a := Sum.elim (fun i => p.1 (i,a.2)) (fun i => p.2 (i,a.2)) a.1
  invFun f := (fun a => f (.inl a.1,a.2), fun a => f (.inr a.1,a.2))
  left_inv _ := rfl
  right_inv f := by
    funext a
    rcases a with ⟨_ | _,_⟩ <;> rfl

theorem net_inl (n : Flow (Side E)) (r : Flow (Step E m)) (i : Side E) :
    Arrow.net (join E m (n,r)) (.inl i) = Arrow.net n i := rfl

theorem net_inr (n : Flow (Side E)) (r : Flow (Step E m)) (a : Step E m) :
    Arrow.net (join E m (n,r)) (.inr a) = Arrow.net r a := rfl

theorem terminal_apply (u v : E → V) (x : Vertex V E m → Circle) (i : Side E) :
    χ u v (.inl i) x = x (.inl (src u v i)) / x (.inl (dst V i)) /
      ∏ j : Fin m, x (.inr (i,j)) := by
  change XY.Current.evalHom x (χ u v (.inl i)) = _
  rw [χ, map_div, map_prod]
  rfl

theorem step_apply (u v : E → V) (x : Vertex V E m → Circle) (a : Step E m) :
    χ u v (.inr a) x = x (.inr a) := rfl

variable [Fintype E]

theorem weight_join (k : Side E → ℝ) (c : Step E m → ℝ) (t : E → ℝ)
    (n : Flow (Side E)) (r : Flow (Step E m)) :
    XY.Current.weight (Five.Angular.rate (strength k c) (bias t)) (join E m (n,r)) =
      XY.Current.weight (Five.Angular.rate k (shift t)) n *
      XY.Current.weight (XY.Current.rate c) r := by
  conv_rhs => lhs; rw [XY.Current.weight, Fintype.prod_prod_type]
  conv_rhs => rhs; rw [XY.Current.weight, Fintype.prod_prod_type]
  rw [XY.Current.weight, Fintype.prod_prod_type, Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) rfl (prod_congr rfl fun a _ => prod_congr rfl fun b _ => ?_)
  have hr : Five.Angular.rate (strength k c) (bias t) (.inr a,b) = XY.Current.rate c (a,b) := by
    simp [Five.Angular.rate, Five.Angular.bias, strength, bias, XY.Current.rate]
  rw [hr]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain
end
