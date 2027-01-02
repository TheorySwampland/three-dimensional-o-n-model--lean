module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Child.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Branch.Units

/-! Even when the fixed measurement set is empty, every partial child switch costs at most the missing site factor and the actual microscopic perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Child

open Finset
open Translation (Tilt)
open Precision.Chart (exposed)
open Recovery.Letter (Word)
open Switch.Branch (IndexedPaid)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {m : ℕ} {S : Finset Site}
    {T : Tilt (Word A m)} {t δ K : ℝ} (p : ↥S → Word A m)

def comparison (T : Tilt (Word A m)) (t : ℝ) (p : ↥S → Word A m)
    (f g : Finset Site → ℝ) :=
  determinant (marked T t p) (unmarked T t) (fun U => (Monomial.touch T S p t).re * f U) g

theorem marked_bound (h : T.Disk δ K) (ht : |t| < δ)
    (X : Finset Site) (hx : X ⊆ T.zone \ S) (Y : Finset Site) (hy : Y ⊆ X) :
    |difference (marked T t p) (T.zone \ X) Y / (T.partition t).re| ≤
      2^X.card * (K*|t|)^Y.card :=
  Mask.partial_bound h ht (hx.trans sdiff_subset) hy (fun _ _ => rfl) (symbol_bound T p)

theorem unmarked_bound (h : T.Disk δ K) (ht : |t| < δ)
    (X : Finset Site) (hx : X ⊆ T.zone \ S) (Y : Finset Site) (hy : Y ⊆ X) :
    |difference (unmarked T t) (T.zone \ X) Y / (T.partition t).re| ≤
      2^X.card * (K*|t|)^Y.card := by
  refine Mask.partial_bound (g := fun _ => 1) h ht (hx.trans sdiff_subset) hy ?_
    (fun _ => abs_one.le)
  exact fun _ _ => by simp only [unmarked,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Child
end
