module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Value

/-! The two retained tests agree after the exchange, and the scalar factor from either side is unchanged by the other opening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond

open Network Network.Flow Network.Flow.Room Finset
open QFTInfra.Foundation (radius)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open scoped Classical

variable {κ : Type} {F : Frame κ} {X : Finset Site} {u r A B : ℝ}
    {q s t : Flow.Sphere} {i j x : Item} {k l m n : ℕ}
    {w v : Flow.Family}
variable {g h : Gate F q}
variable {T : Tuning κ} {K : ℝ}
open Transfer (Values openValue)
variable {W V : Values} {d : Transfer.Vector F} {D : Transfer.Dual F}

theorem test_exchange (g h : Gate F q) (W V : Values) (b c : Branch F) :
    h.test W (g.test W V b) c = g.test W (h.test W V c) b := by
  cases b with
  | none => rfl
  | some a =>
    cases c with
    | none => rfl
    | some a' => simp only [Gate.test]; split_ifs <;> rfl

theorem Adjacent.fee (p : Adjacent g h) (hs : Contact.Setup F T u)
    (R : Ready F u r X q (n+1) w) (hg : g.item ∈ nodes w) (hh : h.item ∈ nodes w)
    (hW : Natural F u r X W) (hV : Natural F u r X V)
    (D : Transfer.Dual F) (b c : Branch F) :
    h.fee W (g.test W V b) D (g.follow b w) c = h.fee W V D w c := by
  cases c with
  | none => rfl
  | some a =>
    have he : (if h.enters then g.test W V b else W) = (if h.enters then V else W) := by
      by_cases h₁ : h.enters
      · rw [ite_eq_left h₁,ite_eq_left h₁]
        cases b
        · rfl
        rw [Gate.test,ite_eq_right (p.swap.outer h₁)]
      rw [ite_eq_right h₁,ite_eq_right h₁]
    have hU : Natural F u r X (if h.enters then V else W) := by split <;> assumption
    have S := R.follow hs hg b
    have he' := p.survives R.buffer.legal hg hh b
    rw [Gate.fee,Gate.fee,he,hU _ _ (S.shelf hs he' a) (R.shelf hs hh a)
      (p.shelf R.buffer.legal hg hh b S.buffer.legal a)]

def Stable (u r : ℝ) (X : Finset Site) (q : Flow.Sphere)
    (W : Values) (d : Transfer.Vector F) (D : Transfer.Dual F) (n : ℕ) : Prop :=
  ∀ V, Natural F u r X V → ∀ w v, Ready F u r X q n w → Ready F u r X q n v →
    nodes w = nodes v → openValue F W d D n V w q = openValue F W d D n V v q

def Selectable (u r : ℝ) (X : Finset Site) (q : Flow.Sphere)
    (W : Values) (d : Transfer.Vector F) (D : Transfer.Dual F) (n : ℕ) : Prop :=
  ∀ V, Natural F u r X V → ∀ w, Ready F u r X q (n+1) w →
    ∀ g : Gate F q, g.item ∈ nodes w → openValue F W d D (n+1) V w q = g.expand W V d D n w

theorem Adjacent.twice_value (p : Adjacent g h) (hs : Contact.Setup F T u)
    (hW : Natural F u r X W) (hV : Natural F u r X V)
    (R : Ready F u r X q (n+2) w) (hg : g.item ∈ nodes w) (hh : h.item ∈ nodes w)
    (hu : Selectable u r X q W d D n) :
    g.expand W V d D (n+1) w =
      ∑ b : Branch F, ∑ c : Branch F, g.fee W V D w b * (h.fee W V D w c *
        openValue F W d D n (h.test W (g.test W V b) c) (h.follow c (g.follow b w)) q) := by
  refine sum_congr rfl fun b _ => ?_
  rw [hu _ (Gate.test_natural hW hV g b) _ (R.follow hs hg b) h
    (p.survives R.buffer.legal hg hh b),Gate.expand,mul_sum]
  exact sum_congr rfl fun c _ => by rw [p.fee hs R hg hh hW hV D b c]

theorem Adjacent.swap_value (p : Adjacent g h) (hs : Contact.Setup F T u)
    (hW : Natural F u r X W) (hV : Natural F u r X V)
    (R : Ready F u r X q (n+2) w) (hg : g.item ∈ nodes w) (hh : h.item ∈ nodes w)
    (hu : Selectable u r X q W d D n) (hv : Stable u r X q W d D n) :
    g.expand W V d D (n+1) w = h.expand W V d D (n+1) w := by
  rw [p.twice_value hs hW hV R hg hh hu,p.swap.twice_value hs hW hV R hh hg hu,sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
  have S := R.follow hs hg b
  have T' := R.follow hs hh c
  have he := p.survives R.buffer.legal hg hh b
  have he' := p.swap.survives R.buffer.legal hh hg c
  have ht := Gate.test_natural hW (Gate.test_natural hW hV g b) h c
  rw [hv _ ht _ _ (S.follow hs he c) (T'.follow hs he' b)
    (p.exchange R.buffer.legal hg hh b c S.buffer.legal T'.buffer.legal),
    test_exchange,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond
end
