module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Control

/-! Multiplying the input by the formal variable moves a lower reading to the next order and preserves its entire jet norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

open Finset PowerSeries WordJet WordJet.Shield
open UniqueCFT.Report (Law)
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Meet.Taylor (table)
open Actual.Update (Layers)
open scoped Classical

variable {Ω I : Type} [Fintype Ω] {k j r : ℕ}

theorem read_mul (p : Law Ω) (b : Ω → I) (U W f : Ω → Direction) (v : Direction) :
    Ancestor.reading p U (centeredTest p b W (fun y => f y * v)) =
      Ancestor.reading p U (centeredTest p b W f) * v := by
  have he (x : Ω) : conditional p.mass b W (fun y => f y * v) x =
      conditional p.mass b W f x * v := by
    simp only [conditional,← mul_assoc]
    rw [project_mul (b := b) (V := fun _ => v) p.mass (fun y => W y * f y)
      (fun _ _ _ => rfl),mul_right_comm]
  simp only [Ancestor.reading,average,centeredTest,he,← sub_mul,sum_mul,mul_assoc]

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {q : Letters A} {hq : ∀ S y, 0 < entries q S y}
    {U : Reference.Expansion ℕ A X} {s M : ℕ} {x : X} {δ : ℝ} {H : ℕ → Layers A}

theorem previous (h : Shift.Centered q hq U s (k+1) x M H r δ) :
    Shift.Centered q hq U s k x M H r δ := by
  intro D hD g hg
  let V : Word A (M/2) → Direction := fun y => g y * PowerSeries.X
  have hV : BoundedJet (table q hq (box (M/2))) (k+1) r D V := by
    simpa only [BoundedJet,V,mul_comm _ PowerSeries.X,shift_norm] using hg
  let p := table q hq (box M)
  let L := relative q U s x (box M)
  let F := g ∘ extract (Nat.div_le_self M 2)
  have hh : |coeff (k+1) (Ancestor.reading p L (centeredTest p (Shift.outer M) (Marginal.weight H M)
      (fun y => F y * PowerSeries.X)))| ≤ D*δ := h D hD V hV
  rw [read_mul,mul_comm _ PowerSeries.X,coeff_succ_X_mul] at hh
  exact hh

theorem descend (h : Shift.Centered q hq U s k x M H r δ) (hj : j ≤ k) :
    Shift.Centered q hq U s j x M H r δ := by
  induction hj with
  | refl => exact h
  | step _ ih => exact ih (previous h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end
