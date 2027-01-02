module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Pair

/-! Move the reference of an individual magnetic letter through both charts before reading it at a lattice point. The statement is pointwise in the spin and in the signed argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Reference WordJet PowerSeries Finset
open Lag (replace replace_path replace_constant replace_mul line_zero)
open Arm (Graded)
open Profile (unitSeries unit_graded unit_zero path_mul path_inv path_root)
open scoped Classical

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {R : FormalMultilinearSeries ℝ X X} {f : X → Direction}
    {U V : ℤ → Expansion ℕ A X} {s j k s' j' : ℕ} {P : Profile.Panel A}
    {g : P.Test → X → Direction}

open Actual
open Lag.Panel (Same localWords)
open Lag.Puncture (original)
variable [Fintype A] {T T' : FormalMultilinearSeries ℝ X X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Meet.Reading.Tests A E} {a : E →L[ℝ] ℝ} {u : Row D X}

theorem original_eq (h : Same T U V s j) (ht : T 0 = 0)
    (mark : Fin 2 → A → ℝ) (p : Signal.Mark) (z : A) :
    replace T (fun y => original mark V s j y p z) = fun y => original mark U s j y p z := by
  funext x
  have hv := Profile.test_graded V s (-(j:ℤ)) (Lag.pairTest mark p.2.1)
  unfold original Exchange.Lift.read Relay.Positive.divisor
  rw [replace_mul ht (Graded.constant _) (Lag.reciprocal_graded hv),replace_constant ht,
    Lag.Panel.units ht hv,h.test ht]

theorem original_at (hv : Same T U (localWords a u) s j)
    (hv' : Same T' U (localWords a u) s' j')
    (ht : T 0 = 0) (ht' : T' 0 = 0) (hr : R 0 = 0)
    (hm : Lag.Align.Through k (T'.comp R) T)
    (mark : Fin 2 → A → ℝ) (p : Signal.Mark) (z : A) (x : X) {n : ℕ} (hn : n ≤ k) :
    coeff n (replace R (fun y => original mark U s' j' y p z) x) =
      coeff n (original mark U s j x p z) := by
  rw [← congrFun (original_eq hv ht mark p z) x,← original_eq hv' ht' mark p z,Lag.replace_replace hr]
  let f := fun y => original mark (localWords a u) s j y p z
  change coeff n (replace (T'.comp R) f x) = coeff n (replace T f x)
  rw [replace,replace,Profile.ray,Profile.ray,coeff_mk,coeff_mk,
    (Lag.Align.Through.refl k (Arm.represent f)).comp hm n hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
