module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger.Forest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Batch
import Mathlib.Tactic.Linarith

/-! Record all ancestors up to the horizon appropriate
for a given first level. An outer list and a local renewal list
have different horizons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger

open Finset
open Shield.Tree (Balls Grid shrink family forest InBox Child Far Density Short Spaced Along)
open Sweep (Witness State)
open scoped Classical

variable {T E U : Type} [MetricSpace E] [DecidableEq U] {B : Balls T E}
    {G : Grid E} {w : Witness T} {z y : E} {r D M : ℝ} {m n : ℕ}

open Frontier (Layout Batch Children)
open Shield.Tree (Through roots)
open Sweep (Covered exposed)

variable {L : Layout T} {H : ℕ → Stamp E U}
    {s : State T} {i : T} {R : ℝ} {h b : ℕ} {S : Finset T}

structure Register (H : ℕ → Stamp E U) (B : Balls T E) (L : Layout T)
    (m : ℕ) (D : ℝ) : Prop where
  book : ∀ b I, L.nodes b I = ((H b).book B I).card
  wide : ∀ b, (256:ℝ)^(2*m+1) ≤ (H b).ratio
  paid : ∀ b, (H b).due D ≤ L.width

def layout (H : ℕ → Stamp E U) (B : Balls T E) (level : T → ℕ)
    (pivot last width : ℕ) (apart : T → T → Prop)
    (hd : ∀ b i, level i ≤ b + ((H b).packet B i).card)
    (ha : ∀ i, ¬ apart i i) (hs : ∀ i j, apart i j → apart j i) : Layout T where
  level := level
  pivot := pivot
  last := last
  width := width
  apart := apart
  no_self := ha
  symmetric := fun {_ _} => hs _ _
  nodes b I := ((H b).book B I).card
  depth := by
    intro b I i hi
    refine (hd b i).trans (Nat.add_le_add_left (card_le_card ?_) _)
    exact fun u hu => mem_biUnion.mpr ⟨i,hi,hu⟩

def Scattered (L : Layout T) (s : State T) : Prop :=
  ∀ i j, s i = .hit → s j = .hit → i ≠ j → L.apart i j

/-- All marked tasks of the middle-band comparison fit inside the
parent and at a strictly finer level. -/
structure Interior (H : ℕ → Stamp E U) (B : Balls T E) (L : Layout T)
    (s : State T) (i : T) (r : ℝ) : Prop where
  upper : 3*r ≤ 2*B.radius i
  lower : ∀ b, B.radius i ≤ (H b).ratio*r
  close : ∀ j, s j = .first ∨ exposed (s j) → dist (B.center i) (B.center j) ≤ 10*B.radius i
  inside : (H (L.level i)).horizon ≤ (H (L.level i)).ratio*r
  finer : ∀ j, s j = .hit → L.level i < L.level j
  outer : ∀ j, s j = .hit → ∀ k, L.apart i k → L.apart j k

variable [Fintype T]

theorem mass (hw : w ∈ roots G B m n z R r h) (hr : 0 < r) : h+1 ≤ w.tips := by
  obtain ⟨L,hL,hf⟩ := mem_biUnion.mp hw
  rw [← Tree.path_length hL]
  exact Tree.forest_tips hf hr (mem_filter.mp hL).2

theorem Register.shift (hg : Register H B L m D) (hd : Density B m M D)
    (hr : 0 < r) (hi : Interior H B L s i r)
    (ha : Along G B s m n r w) (hs : S ⊆ w.high) (hk : S.card = w.tips)
    (b : ℕ) (I : Finset T) :
    L.nodes b (S ∪ I) ≤ L.nodes b (insert i I) + L.width * S.card := by
  have he : extra ((H b).book B S) ((H b).packet B i) ≤ (H b).due D*S.card := by
    refine (H b).local_extra hd (hg.wide b) hr ha hs hk ?_
    intro j hj y hy
    refine (H b).descend _ _ _ _ hr hi.upper (hi.lower b) ?_
    linarith only [hi.upper,hi.close j hj,hy,dist_comm y (B.center j),
      dist_triangle (B.center i) (B.center j) y,B.positive i]
  rw [hg.book,hg.book,Stamp.book,Stamp.book,union_biUnion,biUnion_insert,add_comm]
  exact (extra_shift _ _ _).trans (Nat.add_le_add_right
    (he.trans (Nat.mul_le_mul_right _ (hg.paid b))) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger
end
