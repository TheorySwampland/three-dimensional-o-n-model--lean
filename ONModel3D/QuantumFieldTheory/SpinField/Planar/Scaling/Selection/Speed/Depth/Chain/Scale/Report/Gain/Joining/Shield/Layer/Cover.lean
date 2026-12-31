module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Position

/-! An edge cut by the final interface is read at all available grades
of its parent close enough to the far endpoint. The initial record
supplies any remaining grades. -/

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

variable {T E : Type}  [MetricSpace E] {B : Board Λ A}
    {G : Balls T E} {Z : Zone G} {s : State T} {P : Panel T (∀ i, A i)}
    {D F : Evidence (∀ i, A i)} {a b u v : Draw Λ (∀ i, A i)}
    {J : T → Draw Λ (∀ i, A i) → ℝ}

open March (Inside Legal active_on_cut)
open StatisticalMechanics
variable {N : Station B P} {r : ℝ}

variable {M : Position N Z}

namespace Position

def Nearby (_M : Position N Z) (i : I) (p : E) (x y : Draw Λ (∀ i, A i)) :=
  ∀ t, Z.use t → N.source t = i → dist (G.center t) p ≤ G.radius t/30 →
    (P.one t).same x y

theorem matched {p : E} (hc : Closed Z s) (hs : Shared P s x y)
    (h : ¬ (Inside Z s (M.cell i) ↔ Inside Z s p)) :
    M.Nearby i p x y := by
  intro t ht hi hd
  have he : dist (G.center t) (M.cell i) ≤ G.radius t/30 := by
    rw [← hi,M.bound t ht,dist_self]
    exact div_nonneg (G.positive t).le (by norm_num)
  apply hs.one t
  apply March.Active.agree _ hc
  by_cases ha : Inside Z s (M.cell i)
  · exact active_on_cut ht ha (fun hp => h (iff_of_true ha hp)) he hd
  exact active_on_cut ht (by by_contra hp; exact h (iff_of_false ha hp)) ha hd he

structure Cover (M : Position N Z) (s : State T) (F : Evidence (∀ i, A i)) : Prop where
  letters : ∀ i j, B.child i j → ¬ (Inside Z s (M.cell i) ↔ Inside Z s (M.cell j)) →
    ∀ x y, F.same x y → M.Nearby i (M.cell j) x y → B.label j x y
  raw : ∀ i j, B.raw i j → ¬ (Inside Z s (M.cell i) ↔ Inside Z s (M.spin j.val)) →
    ∀ x y, F.same x y → M.Nearby i (M.spin j.val) x y → x.1 j = y.1 j

variable [Fintype I]

theorem Cover.cross (h : M.Cover s F) (hc : Closed Z s) (hf : F.same x y)
    (hs : Shared P s x y) : B.Cross (M.raw s) (M.atoms s) x y := by
  constructor
  · intro i j he hu
    rw [M.cell_mem,M.cell_mem] at hu
    exact h.letters i j he hu x y hf (matched hc hs hu)
  intro i j he hu
  rw [M.cell_mem,M.spin_mem j.property] at hu
  exact h.raw i j he hu x y hf (matched hc hs hu)

end Position

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
