module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Spread.Measure
import Mathlib.Tactic.Positivity

/-! Project any real cylinder into the full observation box using the same letter law. The moment bound is unchanged even when the support is empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover

open Filter Finset Reference Actual
open Meet.Taylor (table)
open Meet.Reading (project)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment Image table_integral)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {E : Finset Site} {r a n H : ℕ} {D : ℝ}

theorem moment (hp : ∀ S z, 0 < entries p S z) (hr : 0 < r)
    (hs : E ⊆ box n) {f : (↥E → A) → ℝ} (hf : Moment (table p hp E) r 1 f) :
    Reverse.normAt p r (f ∘ project hs) ≤ 1 := by
  have hi : Image (table p hp (box n)) (table p hp E) (project hs) := by
    apply Image.of_mean
    intro z
    rw [table_integral,table_integral]
    rfl
  exact (Update.Ring.moment_iff hp hr _).mp ((hi.moment f).mpr hf)

theorem test_bound (hp : ∀ S z, 0 < entries p S z) (he : p = q) (hr : 0 < r)
    {L : Reverse.Row A H} (hc : Reverse.Cost q r a D L) (hD : 0 ≤ D)
    (hs : E ⊆ box n) (hn : n ≤ H) {f : (↥E → A) → ℝ} (hf : Moment (table p hp E) r 1 f) :
    |L (Reverse.lift hn (f ∘ project hs))| ≤ D*(1+n)^a := by
  subst q
  exact (hc.bound n hn _).trans
    (mul_le_of_le_one_right (by positivity) (moment hp hr hs hf))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover
end
