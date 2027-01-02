module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Pair

/-! Two signed visits of the same physical row have identical conditioned panels through the requested degree, even for a growing number of magnetic legs. -/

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
variable [Fintype A] {T T' : FormalMultilinearSeries ℝ X X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Meet.Reading.Tests A E} {a : E →L[ℝ] ℝ} {u : Row D X}

theorem tested (h : Same T U V s j) (ht : T 0 = 0) (P : Profile.Panel A) :
    replace T (P.series (Profile.test V s (-(j:ℤ)))) = P.series (Profile.test U s (-(j:ℤ))) := by
  funext x
  rw [panel (P := P) ht (fun a => Profile.test_graded V s (-(j:ℤ)) a)]
  simp only [h.test ht]

theorem compare (hv : Same T U (localWords a u) s j)
    (hv' : Same T' U (localWords a u) s' j')
    (ht : T 0 = 0) (ht' : T' 0 = 0) (hr : R 0 = 0)
    (hm : Lag.Align.Through k (T'.comp R) T) (P : Profile.Panel A)
    (x : X) {n : ℕ} (hn : n ≤ k) :
    coeff n (replace R (P.series (Profile.test U s' (-(j':ℤ)))) x) =
      coeff n (P.series (Profile.test U s (-(j:ℤ))) x) := by
  rw [← tested hv ht,← tested hv' ht',Lag.replace_replace hr]
  let f := P.series (Profile.test (localWords a u) s (-(j:ℤ)))
  change coeff n (replace (T'.comp R) f x) = coeff n (replace T f x)
  rw [replace,replace,Profile.ray,Profile.ray,coeff_mk,coeff_mk,
    (Lag.Align.Through.refl k (Arm.represent f)).comp hm n hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
