module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Bias

/-! Preserve the code of every task on the final cut. The atom and
its child inputs switch together. A first mark stays on its own
side, and a bulk mark leaves its entire recorded box untouched. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Frontier (Ordered)
open Raw (Draw Evidence)
open Raw.Exchange (splice patch Rows)
open scoped Classical ENNReal

variable {I : Type} {A : I → Type} {Λ S : Finset Site} {R : Finset I}
    {i j : I} {x y z : Draw Λ (∀ i, A i)}

open Raw (Panel Pair)
open Raw.Exchange (Aligned splice Fits Carries block)
open Sweep (State Status)
open March (mark Active Zone Closed)
open Shield.Tree (Balls)

variable {T E : Type} [Fintype T] [MetricSpace E] {B : Board Λ A}
    {G : Balls T E} {Z : Zone G} {s : State T} {P : Panel T (∀ i, A i)}
    {D F : Evidence (∀ i, A i)} {a b u v : Draw Λ (∀ i, A i)}
    {J : T → Draw Λ (∀ i, A i) → ℝ}

structure Station (B : Board Λ A) (P : Panel T (∀ i, A i)) where
  source : T → I
  single : ∀ i x y, B.Cell (source i) x y → (P.one i).same x y

variable {N : Station B P}

structure Guard (N : Station B P) (s : State T) (R : Finset I) : Prop where
  first : ∀ j, s j = .first → N.source j ∉ R
  bulk : ∀ j, Sweep.exposed (s j) → ∀ u v, (P.all j).code u (patch R u v)

omit [Fintype T] in
theorem Shared.flip (h : Shared P s x y) : Shared P s y x :=
  ⟨fun _ he => (h.one _ he).symm⟩

omit [Fintype T] in
theorem Guard.item (h : Guard N s R) (hc : B.Cross S R u v) (hs : Shared P s u v)
    (j : T) : (P.item j (s j)).code u.2 (patch R u.2 v.2) := by
  cases he : s j
  · rfl
  · by_cases hn : N.source j ∈ R
    · exact ((hs.one j he).trans (N.single j _ _ (hc.new hn))).2
    exact (N.single j _ _ (hc.old hn)).2
  · exact (N.single j _ _ (hc.old (h.first j he))).2
  · exact h.bulk j (.inl he) _ _
  exact h.bulk j (.inr he) _ _

theorem Guard.stage (h : Guard N s R) (hc : B.Cross S R u v)
    (hs : Shared P s u v) (hx : (P.stage D s).same x u)
    (hd : D.code u.2 (patch R u.2 v.2)) :
    (P.stage D s).code x.2 (patch R u.2 v.2) :=
  (P.stage D s).equiv.trans hx.2 ⟨hd,fun j => h.item hc hs j⟩

variable [∀ i, Fintype (A i)] {K : Ordered I A (Pattern 2 Λ)}

theorem Guard.fits (h : Guard N s R) (hc : Closed Z s) (hw : Wall P Z s S Λ)
    (hp : Pair P J D F a b s x y) (he : Aligned D F x y S)
    (hk : B.Feeds K)
    (hh : ∀ u v, (P.stage D s).same x u → (P.stage F s).same y v → B.Cross S R u v)
    (hl : ∀ u v, D.same a u → F.same b v → D.code u.2 (patch R u.2 v.2))
    (hr : ∀ u v, D.same a u → F.same b v → F.code v.2 (patch R v.2 u.2)) :
    Fits (P.stage D s) (P.stage F s) x y S R K where
  aligned := hw.aligned hp he
  collar := hw.collar_matched hc hp
  left _ _ hu hv := h.stage (hh _ _ hu hv) (shared hp hu hv) hu
    (hl _ _ (hp.left.trans ((P.prior _ _).same hu)) (hp.right.trans ((P.prior _ _).same hv)))
  right _ _ hu hv := h.stage (hh _ _ hu hv).symm (shared hp hu hv).flip hv
    (hr _ _ (hp.left.trans ((P.prior _ _).same hu)) (hp.right.trans ((P.prior _ _).same hv)))
  rows _ _ hu hv := ⟨(hh _ _ hu hv).rows hk,(hh _ _ hu hv).symm.rows hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
