module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root.Copy

/-! An active end lies in a component disjoint from the protected
set. Following one edge and removing that copy preserves the
condition, without a restriction on the other color of this edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root

open MeasureTheory NonGaussian Colour
open NonGaussian.Bridge (Graph)
open NonGaussian.Bridge.Chain
open StatisticalMechanics.PhaseDiagram.XY.Current (Arrow)
open Stress.Fixed.Gap.Arm.Band.Path (Network)
open scoped ENNReal Classical

variable {I E : Type} (g : Graph I E)

def link (n : Config E) (c : Fin 2) :=
  (Network.mk g.left g.right).Linked fun e => decide (0 < n c e)

def Free (B S : I → Prop) (n : Config E) (c : Fin 2) (a : I) : Prop :=
  Safe g B S n ∧ ∀ i, B i → ¬ link g n c i a

variable {g} {n n' : Config E} {B S : I → Prop} {x y : I} {c : Fin 2}

theorem link_mono (h : n ≤ n') (hl : link g n c x y) : link g n' c x y :=
  fun f hf => hl f fun e he => hf e
    (decide_eq_true (lt_of_lt_of_le (of_decide_eq_true he) (h c e)))

theorem safe_mono (h : n ≤ n') (hs : Safe g B S n') : Safe g B S n := by
  rintro c ⟨x,y,hx,hy,hl⟩
  exact hs c ⟨x,y,hx,hy,link_mono h hl⟩

theorem Free.out (h : Free g B S n c x) : ¬ B x :=
  fun hx => h.2 x hx (Network.Linked.refl _ _ _)

theorem Free.of_source (hs : Safe g B S n) (hx : S x) (c : Fin 2) :
    Free g B S n c x :=
  ⟨hs,fun i hi h => hs c ⟨i,x,hi,hx,h⟩⟩

theorem Free.move (u : Arrow E) (h : Free g B S (bump c u.1 n) c (g.tail u)) :
    Free g B S n c (g.head u) := by
  have hm : n ≤ bump c u.1 n := fun _ _ => Nat.le_add_right _ _
  have he : link g (bump c u.1 n) c (g.left u.1) (g.right u.1) :=
    Network.Linked.edge _ (e := u.1) (by simp [bump_same])
  have hh : link g (bump c u.1 n) c (g.head u) (g.tail u) := by
    rcases u with ⟨e,_|_⟩
    · exact Network.Linked.symm he
    exact he
  exact ⟨safe_mono hm h.1,fun i hi hl => h.2 i hi (Network.Linked.trans (link_mono hm hl) hh)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root
end
