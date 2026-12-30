module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Second
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A ball meeting the fourfold box obeys the local
size limit. Keeping this condition local lets one use a single
chain for successive smaller crossings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree

open Finset
open Sweep (State Status exposed)
open scoped Classical

structure Grid (E : Type) [MetricSpace E] where
  net : E → ℝ → ℝ → Finset E
  constant : ℝ
  positive : 0 < constant
  close : ∀ {z x R r}, dist z x ≤ R → 0 < r → ∃ y ∈ net z R r, dist y x ≤ r
  count : ∀ z R r, 0 ≤ R → 0 < r →
    ((net z R r).card:ℝ) ≤ constant*(1+R/r)^3

def shrink (r : ℝ) (n : ℕ) := r/256^n

variable {T E : Type} [MetricSpace E] {B : Balls T E} {G : Grid E}
    {p : T → Prop} {s : State T} {a b i : T} {z y x : E} {r d R : ℝ}
    {m j n : ℕ}

theorem shrink_succ (r : ℝ) (n : ℕ) : shrink r (n+1) = shrink (r/256) n := by
  rw [shrink,shrink,pow_succ',div_mul_eq_div_div]

theorem shrink_pos (hr : 0 < r) (n : ℕ) : 0 < shrink r n := by
  unfold shrink
  positivity

theorem shrink_le (hr : 0 < r) (n : ℕ) : shrink r n ≤ r :=
  div_le_self hr.le (one_le_pow₀ (by norm_num))

def Marked (s : State T) (p : T → Prop) : Prop :=
  ∀ i, p i → s i = .first ∨ exposed (s i)

def Meets (B : Balls T E) (z : E) (r : ℝ) (i : T) : Prop :=
  dist z (B.center i) ≤ 4*r + B.radius i

def Span (B : Balls T E) (p : T → Prop) (z : E) (r : ℝ) : Prop :=
  ∃ a b, Reach B p a b ∧ dist z (B.center a) ≤ r + B.radius a ∧
    2*r ≤ dist z (B.center b) + B.radius b

structure Ready (B : Balls T E) (p : T → Prop) (s : State T) (z : E)
    (r : ℝ) (j : ℕ) : Prop where
  small : ∀ i, p i → Meets B z r i → B.radius i ≤ r/256
  delayed : ∀ i, p i → Meets B z r i → exposed (s i) → B.radius i ≤ shrink r (j+1)

theorem Ready.near (h : Ready B p s z r j) (hr : 0 < r) (hi : p i)
    (hm : Meets B z r i) : dist z (B.center i) ≤ 5*r := by
  have hs := h.small i hi hm
  unfold Meets at hm
  linarith only [hr,hs,hm]

theorem Meets.parent (h : Meets B y (r/256) i) (hr : 0 < r) (hy : dist z y ≤ 3*r) :
    Meets B z r i := by
  unfold Meets at *
  linarith only [hr,h,hy,dist_triangle z y (B.center i)]

theorem Span.mark (h : Span B p z r) (hr : 0 < r) (hs : Ready B p s z r j) :
    ∃ i, B.radius i ≤ r/256 := by
  obtain ⟨a,_,ha,h₀,_⟩ := h
  exact ⟨a,hs.small a ha.initial (by unfold Meets; linarith only [hr,h₀])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree
end
