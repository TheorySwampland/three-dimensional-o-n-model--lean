module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Reading.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Terms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Contrast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Near

/-! Move the translated test, leaving the higher-order coefficients on their original panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Actual.Update (Layers)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {q : Letters A}
    {s k r n N M : ℕ} {v : Site} {d D c B δ : ℝ} {H : ℕ → Layers A}

open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open StatisticalMechanics (mem_move)
open Critical.Cut (box_subset)
open Real (exp)

local notation "τ" => StatisticalMechanics.move


open Actual.Lattice (Compatible read)
open Chain.Scale.Report.Gain.Carrier.Tier (move_zero)

variable {S V : Finset Site} {U : Reference.Expansion ℕ A X} {x : X}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem read_zero (U : Reference.Expansion ℕ A X) (s k : ℕ) (x : X)
    (f : (↥S → A) → ℝ) :
    read U s k x 0 f = ∑ y, f y * U S y s k (fun _ => x) := by
  have hU (V : Finset Site) (h : τ 0 S = V) :
      read U s k x 0 f = ∑ y, f (crop h.le y) * U V y s k (fun _ => x) := by
    subst V
    rfl
  rw [hU S (move_zero _)]
  refine sum_congr rfl fun y _ => ?_
  have he : crop (move_zero S).le y = y := by
    funext i
    exact congrArg y (Subtype.ext (zero_add _))
  rw [he]

theorem read_small (hq : ∀ S y, 0 < entries q S y) (hh : Homogeneous q)
    (hc : Compatible U) (h : τ v S ⊆ V) (f : (↥S → A) → ℝ) :
    coeff k (reading (table q hq S) (translated q U s x v S) (fun y => C (f y))) =
      coeff k (reading (table q hq V) (relative q U s x V) (fun y => C (f (crop h y)))) := by
  rw [reading,reading,coefficient_read,coefficient_read]
  have he := hc s k x 0 v h f
  rw [zero_add,read_zero,read_terms U s x hq hh] at he
  refine Eq.trans ?_ (Eq.trans he.symm ?_)
  · exact sum_congr rfl fun y _ => mul_assoc _ _ _
  refine sum_congr rfl fun y _ => ?_
  rw [relative_coeff]
  change f (crop h y)*_ = entries q _ _ * _ * (_ / _)
  rw [mul_comm (entries q V y),mul_assoc,mul_div_cancel₀ _ (hq V y).ne']

theorem lift_reading (hq : ∀ S y, 0 < entries q S y) (hh : Homogeneous q)
    (hc : Compatible U) (h : τ v S ⊆ V) (F : (↥S → A) → Direction) :
    coeff k (reading (table q hq S) (translated q U s x v S) F) =
      coeff k (reading (table q hq V) (relative q U s x V) (F ∘ crop h)) := by
  rw [reading_terms,reading_terms _ _ (F ∘ crop h)]
  exact sum_congr rfl fun i _ => read_small hq hh hc h (fun y => coeff i (F y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift
end
