module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Primitive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Perturb
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.Positivity

/-! Read a Hilbert test through one common finite likelihood cutoff before changing the letter law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change

open Finset Filter Reference MeasureTheory
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Meet.Reading (positive project Hilbert record)
open Meet.Taylor (table)
open Recovery.Letter (Word)
open Chain.Scale.Report (distance distance_nonneg moment_le)
open Chain.Scale.Report.Gain.Interior (sharp sharp_change discarded_moment good discarded)
open Chain.Scale.Report.Gain.Carrier (Decays sharpen sharp_sum word_moment)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord partial_expand NormLE layers_tail)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed expand_one)
open Actual.Update (Layers)
open Actual.Reverse (Test normAt normAt_nonneg normAt_power)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {F : Layers A} {k J m n a : ℕ} {D C d y r : ℝ}
    (hp : ∀ L x, 0 < entries p L x) (hq : ∀ L x, 0 < entries q L x)
open Chain.Scale.Report.Gain.Carrier.Balance (crop move_inside expand_crop flow)
open Chain.Scale.Report.Gain.Carrier (lp_localize sharp_translate translated_mean)
open Meet.Restart.Layer (translate)
open StatisticalMechanics (move)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Meet.Reading (Sample)
open UniqueCFT.Report
variable {N s : ℕ} {u : Site}

def through (hp : ∀ L x, 0 < entries p L x) (q : Letters A) (N : ℕ) :
    Hilbert p →ₗ[ℝ] Hilbert q where
  toFun X := (Hilbert.tests q).expand (box N)
    (sharp p q (box N) (fun x => (Hilbert.sample p hp).average (box N) x X))
  map_add' X Y := by
    simp only [← Meet.Correction.expand_apply,← map_add]
    congr 1
    funext x
    by_cases h : Chain.Scale.Report.Gain.Interior.good p q (box N) x <;> simp [sharp,h]
  map_smul' c X := by
    simp only [← Meet.Correction.expand_apply,← map_smul,RingHom.id_apply]
    congr 1
    funext x
    by_cases h : Chain.Scale.Report.Gain.Interior.good p q (box N) x <;> simp [sharp,h]

theorem through_word (q : Letters A) (N : ℕ) (f : Test A N) :
    through hp q N ((Hilbert.tests p).expand (box N) f) =
      (Hilbert.tests q).expand (box N) (sharp p q (box N) f) := by
  refine congrArg ((Hilbert.tests q).expand (box N)) (congrArg (sharp p q (box N)) (funext fun x => ?_))
  exact (Hilbert.sample p hp).average_expand (Subset.refl _) f x

include hp hq in
theorem through_error {X : Hilbert p} (hk : 0 < k) (h : NormLE p k D X) (N : ℕ) :
    NormLE q k (2*D) (through hp q N X) := by
  let f := fun x => (Hilbert.sample p hp).average (box N) x X
  have hf := lp_localize hp hk (box N) h
  rw [Sample.localize_apply,Sample.projection] at hf
  have ha : normAt p k (f - fun _ => 0) ≤ D := by
    change normAt p k (f - 0) ≤ _
    rw [sub_zero]
    exact hf.2
  have hu := gate_difference hp hq hk f ha
  have hz : sharp p q (box N) (fun _ => 0) = 0 := by
    funext x
    simp [sharp]
  rw [hz,sub_zero] at hu
  exact ⟨Chain.Scale.Report.Gain.Carrier.Transport.expand_memLp ..,hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change
end
