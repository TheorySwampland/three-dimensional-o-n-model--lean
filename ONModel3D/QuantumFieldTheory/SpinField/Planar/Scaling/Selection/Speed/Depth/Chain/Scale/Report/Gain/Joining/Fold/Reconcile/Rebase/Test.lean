module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Pair

/-! Express the original product as an unconditioned real test times the reciprocals of its measured pair roots. Transport both factors on the same local chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Rebase

open Filter Reference PowerSeries WordJet Finset Actual
open Lag (read normalize replace)
open Lag.Panel (Same)
open Lag.Puncture (source)
open Survey (Index)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U V : ℤ → Expansion ℕ A X} {lab : Fin 2 → A → ℝ}
    {w : List Signal.Mark} {S : Finset Site} {s j s' j' k n : ℕ}
    {T T' B : FormalMultilinearSeries ℝ X X}

def letters (lab : Fin 2 → A → ℝ) (w : List Signal.Mark) (h : ∀ i : Index w, (w.get i).1 ∈ S)
    (a : ↥S → A) : ℝ :=
  ∏ i : Index w, lab (w.get i).2.2 (a ⟨(w.get i).1,h i⟩)

def direct (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X) (s j : ℕ)
    (w : List Signal.Mark) (h : ∀ i : Index w, (w.get i).1 ∈ S) (x : X) :=
  read U s j x (source lab U s j x w h)

theorem factor (h : ∀ i : Index w, (w.get i).1 ∈ S) (x : X) :
    direct lab U s j w h x = read U s j x (fun a => C (letters lab w h a)) *
      normalize lab U s j w x := by
  simp only [direct,Lag.read,Lag.Puncture.source,Lag.Puncture.original,Exchange.Lift.read,letters,
    Relay.Positive.divisor,Lag.normalize,Finset.prod_mul_distrib,map_prod,sum_mul,mul_assoc]

theorem graded (h : ∀ i : Index w, (w.get i).1 ∈ S) :
    Arm.Graded (direct lab U s j w h) := by
  rw [show direct lab U s j w h = fun x =>
    read U s j x (fun a => C (letters lab w h a)) * normalize lab U s j w x from funext (factor h)]
  exact (Lag.read_graded U s j (g := fun _ a => C (letters lab w h a))
    (fun a => Arm.Graded.constant _)).mul (Lag.normalize_graded lab U s j w)

variable [FiniteDimensional ℝ X]

theorem pull (hm : Same T U V s j) (ht : T 0 = 0) (lab : Fin 2 → A → ℝ)
    (h : ∀ i : Index w, (w.get i).1 ∈ S) :
    replace T (direct lab V s j w h) = direct lab U s j w h := by
  funext x
  have hn := Lag.read_graded V s j (g := fun _ a => C (letters lab w h a))
    (fun a => Arm.Graded.constant _)
  rw [show direct lab V s j w h = fun x =>
    read V s j x (fun a => C (letters lab w h a)) * normalize lab V s j w x from funext (factor h),
    Lag.replace_mul ht hn (Lag.normalize_graded lab V s j w),hm.read_constant ht,hm.normalize ht,factor]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Rebase
end
