module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Edge

/-! Two visits with the same local row give the same normalized direct word through the requested degree after composing their argument series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Rebase

open Filter Reference PowerSeries WordJet Finset Actual
open Lag (read normalize replace)
open Lag.Panel (Same localWords)
open Lag.Puncture (source)
open Survey (Index)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U V : ℤ → Expansion ℕ A X} {lab : Fin 2 → A → ℝ}
    {w : List Signal.Mark} {S : Finset Site} {s j s' j' k n : ℕ}
    {T T' B : FormalMultilinearSeries ℝ X X}

variable [FiniteDimensional ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Meet.Reading.Tests A E} {a : E →L[ℝ] ℝ} {u : Row D X}

theorem compare (hv : Same T U (localWords a u) s j)
    (hv' : Same T' U (localWords a u) s' j')
    (ht : T 0 = 0) (ht' : T' 0 = 0) (hb : B 0 = 0)
    (hm : Lag.Align.Through k (T'.comp B) T)
    (lab : Fin 2 → A → ℝ) (h : ∀ i : Index w, (w.get i).1 ∈ S)
    (x : X) (hn : n ≤ k) :
    coeff n (replace B (direct lab U s' j' w h) x) = coeff n (direct lab U s j w h x) := by
  rw [← pull hv ht lab h,← pull hv' ht' lab h,Lag.replace_replace hb]
  let f := direct lab (localWords a u) s j w h
  change coeff n (replace (T'.comp B) f x) = coeff n (replace T f x)
  rw [Lag.replace,Lag.replace,Profile.ray,Profile.ray,coeff_mk,coeff_mk,
    (Lag.Align.Through.refl k (Arm.represent f)).comp hm n hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Rebase
end
