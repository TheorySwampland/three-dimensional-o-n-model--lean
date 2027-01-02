module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Test
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Read the absolute pair in either list order on its two actual sites. The support proof never enters the product of the two observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio

open Critical Network Filter Reference PowerSeries WordJet
open Meet (PositiveScale depth window)
open Selection.Path Selection.Path.Series Meet.Resolvent
open Network.Flow (Frame Wide)
open Network.Flow.Mark (Book)
open Real (exp)
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {o : F.Tables} {u : Wide}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)}
    {s k n j m : ℕ} {a : ℤ} {x : X} {l : Filter ℕ} {w : ℕ → ℝ}

open Lag (pairSites)
open Survey (axis Index)
open Reconcile.Rebase (direct)
open Finset

def pair (D e f : ℕ) : List Signal.Mark :=
  [(0,e,0),(axis D,f,0)]

theorem included {D e f : ℕ} {w : List Signal.Mark} (hw : w.Perm (pair D e f)) :
    ∀ i : Index w, (w.get i).1 ∈ pairSites D := by
  intro i
  have h := hw.mem_iff.mp (List.get_mem w i)
  rcases List.mem_cons.mp h with h | h
  · rw [h]
    simp [pairSites]
  rw [List.mem_singleton.mp h]
  simp [pairSites]

theorem source_product (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (x : X) (w : List Signal.Mark) {S : Finset Site}
    (h : ∀ i : Index w, (w.get i).1 ∈ S) (z : ↥S → A) :
    Lag.Puncture.source mark U s j x w h z =
      (w.map fun p => if hz : p.1 ∈ S then Lag.Puncture.original mark U s j x p (z ⟨p.1,hz⟩)
        else 0).prod := by
  rw [← Fin.prod_univ_fun_getElem,Lag.Puncture.source]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : w[i.val].1 ∈ S := h i
  simp only [List.get_eq_getElem,dite_eq_left hi]

theorem same (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (x : X) {w v : List Signal.Mark} {S : Finset Site}
    (h : ∀ i : Index w, (w.get i).1 ∈ S) (h' : ∀ i : Index v, (v.get i).1 ∈ S)
    (hv : w.Perm v) :
    direct mark U s j w h x = direct mark U s j v h' x := by
  refine congrArg (Lag.read U s j x) (funext fun z => ?_)
  rw [source_product,source_product]
  exact (hv.map _).prod_eq

theorem evaluate (F : Frame κ) (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (x : X) (a : ℤ) (m D : ℕ) (i : Fin 2) {w : List Signal.Mark}
    (h : w.Perm (pair D (distance F j a (if i = 0 then 0 else m)) (distance F j a 0))) :
    direct mark U s j w (included h) x = measured F mark U s j x a m D i := by
  rw [same mark U s j x (included h) (included (List.Perm.refl _)) h]
  refine Eq.trans ?_ (two mark U s j x D (distance F j a (if i = 0 then 0 else m))
    (distance F j a 0))
  refine congrArg (Lag.read U s j x) (funext fun z => ?_)
  rw [source_product]
  simp [pair,pairSites]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio
end
