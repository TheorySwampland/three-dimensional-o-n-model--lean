module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Depth

/-! The intrinsic opening recursion evaluates both factors on the scalar background. It has the same exchange law as the marked recursion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Proper Buffered Ample)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Diamond (Gate Branch Adjacent)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {w z : Flow.Family} {i j : Item} {n m : ℕ} {g h : Gate F q}
    {W : Values}

def expanded (W : Values) (D : Transfer.Dual F) (E : ℕ → Values)
    (g : Gate F q) (n : ℕ) (w : Flow.Family) :=
  ∑ b : Branch F, g.fee W W D w b * E n (g.follow b w)

structure Scheme (F : Frame κ) (q : Flow.Sphere) (W : Values) (D : Transfer.Dual F)
    (E : ℕ → Values) : Prop where
  fit : Fit F
  placement : Slot.Placement F (1/3)
  symmetric : Symmetric F W
  clear : ∀ n w z, Quota F q n w → Quota F q n z → Room.tag (w,q) ∉ F.blocked →
    Room.tag (z,q) ∉ F.blocked → nodes w = nodes z → E n w = E n z
  step : ∀ n w, Quota F q (n+1) w → ∀ g : Gate F q, g.item ∈ nodes w →
    g.ball = F.gate (Room.tag (w,q)) → E (n+1) w = expanded W D E g n w

variable {D : Transfer.Dual F} {E : ℕ → Values}

def Selectable (q : Flow.Sphere) (W : Values) (D : Transfer.Dual F) (E : ℕ → Values) (n : ℕ) :=
  ∀ w, Quota F q (n+1) w → ∀ g : Gate F q, g.item ∈ nodes w →
    E (n+1) w = expanded W D E g n w

def Stable (F : Frame κ) (q : Flow.Sphere) (E : ℕ → Values) (n : ℕ) :=
  ∀ w z, Quota F q n w → Quota F q n z → nodes w = nodes z → E n w = E n z

namespace Scheme

variable (S : Scheme F q W D E)
include S

theorem fee {g : Gate F q} (R : Quota F q n w) (R' : Quota F q m z)
    (hg : g.item ∈ nodes w) (hg' : g.item ∈ nodes z)
    (he : ∀ a, nodes (g.shelf a w) = nodes (g.shelf a z)) (b : Branch F) :
    g.fee W W D w b = g.fee W W D z b := by
  cases b with
  | none => rfl
  | some a =>
    simp only [Gate.fee,ite_self]
    exact congrArg (-D a * ·) (S.symmetric _ _
      (R.shelf S.fit S.placement hg a) (R'.shelf S.fit S.placement hg' a) (he a))

theorem twice (p : Adjacent g h) (R : Quota F q (n+2) w)
    (hg : g.item ∈ nodes w) (hh : h.item ∈ nodes w)
    (hu : Selectable q W D E n) :
    expanded W D E g (n+1) w =
    ∑ b : Branch F, ∑ c : Branch F, g.fee W W D w b *
      (h.fee W W D w c * E n (h.follow c (g.follow b w))) := by
  refine sum_congr rfl fun b _ => ?_
  have R' := R.follow S.fit S.placement hg b
  have he := p.survives R.proper.legal hg hh b
  rw [hu _ R' h he,expanded,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have hp := S.fee R' R he hh
    (p.shelf R.proper.legal hg hh b R'.proper.legal) c
  rw [hp]

theorem exchange (p : Adjacent g h) (R : Quota F q (n+2) w)
    (hg : g.item ∈ nodes w) (hh : h.item ∈ nodes w)
    (hu : Selectable q W D E n) (hs : Stable F q E n) :
    expanded W D E g (n+1) w = expanded W D E h (n+1) w := by
  rw [S.twice p R hg hh hu,S.twice p.swap R hh hg hu,sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
  have R' := R.follow S.fit S.placement hg b
  have R'' := R.follow S.fit S.placement hh c
  have he := p.survives R.proper.legal hg hh b
  have he' := p.swap.survives R.proper.legal hh hg c
  rw [hs _ _ (R'.follow S.fit S.placement he c) (R''.follow S.fit S.placement he' b)
    (p.exchange R.proper.legal hg hh b c R'.proper.legal R''.proper.legal),mul_left_comm]

end Scheme

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end
