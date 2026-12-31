module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Basin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mean.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor.Variation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Integrate the array variation bound using translation invariance. The constants do not depend on the test within a fixed supremum ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

namespace Restart

variable {A : Type} [Fintype A] {m n : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {μ : FieldLaw 2} {P Q U W : Reader A}
    {Δ a u κ δ r : ℝ}


open Recovery.Letter (Word)
open Meet.Restart (shift preserving)
open UniqueCFT.Report (Law)

variable {C : ℝ} {f : Word A n → ℝ}

theorem pointwise (P : Reader A) (hf : ∀ x, |f x| ≤ C) (ω : Field 2) :
    |mean P n f ω| ≤ C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, C * probability P (box n) x ω := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hp := (Image.weight_bounds P (box n) x ω).1
      rw [abs_mul,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_right (hf x) hp
    _ = C := by rw [← Finset.mul_sum,Image.weight_total,mul_one]

theorem mean_change (hμ : ConformalLaw μ Δ) (P Q : Reader A) (hC : 0 ≤ C)
    (hf : ∀ x, |f x| ≤ C) :
    (∫ ω, |mean P n f ω - mean Q n f ω| ∂μ.toMeasure) ≤
      C * ((box n).card * cost μ P Q) := by
  let d := Variation (signed P Q)
  let S := fun (i : ↥(box n)) => d ∘ Meet.Restart.shift i.val
  have hi : Integrable d μ.toMeasure := discrepancy_integrable μ P Q
  have hs (i) (_ : i ∈ Finset.univ) : Integrable (S i) μ.toMeasure :=
    (Meet.Restart.preserving hμ i.val).integrable_comp_of_integrable hi
  have he (i) : (∫ ω, S i ω ∂μ.toMeasure) = cost μ P Q := by
    have ht := Meet.Restart.preserving hμ i.val
    exact ((integral_map ht.measurable.aemeasurable
      (show AEStronglyMeasurable d (Measure.map (Meet.Restart.shift i.val) μ.toMeasure) by
        rw [ht.map_eq]; exact hi.aestronglyMeasurable)).symm).trans
        (by rw [ht.map_eq]; rfl)
  have hw : (∫ ω, C * (∑ i, S i ω) ∂μ.toMeasure) = C * ((box n).card * cost μ P Q) := by
    rw [integral_const_mul,integral_finsetSum _ hs]
    simp [he]
  rw [← hw]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((integrable_finsetSum _ hs).const_mul C) (.of_forall fun ω => ?_)
  let A₀ (U : Reader A) (i : ↥(box n)) := U.sensor.read ω i.val
  have ha := Letter.Packet.Sensor.array_bound (A₀ P) (A₀ Q)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha hC)
  simp only [mean,← Finset.sum_sub_distrib,← mul_sub,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)

theorem column_square (hμ : ConformalLaw μ Δ) (P Q : Reader A) (hC : 0 ≤ C)
    (hf : ∀ x, |f x| ≤ C) :
    (∫ ω, (mean P n f ω - mean Q n f ω)^2 ∂μ.toMeasure) ≤
      (2*C*C*(box n).card) * cost μ P Q := by
  have hi := ((mean_mem P n f μ 1).integrable (by norm_num)).sub
    ((mean_mem Q n f μ 1).integrable (by norm_num))
  have ht := mul_le_mul_of_nonneg_left (mean_change hμ P Q hC hf)
    (show 0 ≤ 2*C by positivity)
  rw [← integral_const_mul] at ht
  refine (le_trans ?_ ht).trans_eq (by ring)
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hi.abs.const_mul (2*C)) (.of_forall fun ω => ?_)
  have he : |mean P n f ω - mean Q n f ω| ≤ 2*C :=
    (abs_sub _ _).trans ((add_le_add (pointwise P hf ω) (pointwise Q hf ω)).trans_eq (two_mul C).symm)
  dsimp only
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_right he (abs_nonneg _)

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
