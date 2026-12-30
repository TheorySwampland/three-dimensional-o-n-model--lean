module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Testing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Rebase.Reader
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Marker.Word
import Mathlib.Tactic.NormNum

/-! Measure the full probability discrepancy in the square mean over
one common field. Rebasing both readers preserves this distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval

open Reference MeasureTheory Critical
open Selection.Letter.Packet.Field
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {P Q T : Reader A} {B θ : ℝ}

def distance (μ : FieldLaw 2) (P Q : Reader A) : ℝ :=
  lpNorm (Variation (signed P Q)) 2 μ.toMeasure

private theorem measurable (P Q : Reader A) : Measurable (Variation (signed P Q)) :=
  Finset.measurable_sum _ fun b _ => ((P.measurable b).sub (Q.measurable b)).abs

private theorem mem (μ : FieldLaw 2) (P Q : Reader A) :
    MemLp (Variation (signed P Q)) 2 μ.toMeasure := by
  refine MemLp.of_bound (measurable P Q).aestronglyMeasurable 2 (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (variation_nonneg _ _)]
  exact discrepancy _ _

theorem distance_eq (μ : FieldLaw 2) (P Q : Reader A) :
    distance μ P Q = Real.sqrt (∫ ω, Variation (signed P Q) ω ^ 2 ∂μ.toMeasure) :=
  Low.norm_square (measurable P Q).aestronglyMeasurable

theorem distance_le (μ : FieldLaw 2) (hB : 0 ≤ B)
    (h : ∀ ω, Variation (signed P Q) ω ≤ B) : distance μ P Q ≤ B := by
  refine (lpNorm_mono_real (memLp_const B) (fun ω => ?_)).trans_eq ?_
  · rw [Real.norm_of_nonneg (variation_nonneg _ _)]
    exact h ω
  rw [lpNorm_const' (by norm_num) (by simp),probReal_univ,Real.one_rpow,mul_one,
    Real.norm_of_nonneg hB]

theorem distance_bound (μ : FieldLaw 2) (P Q : Reader A) : distance μ P Q ≤ 2 :=
  distance_le μ zero_le_two fun _ => discrepancy _ _

theorem triangle (μ : FieldLaw 2) (P T Q : Reader A) :
    distance μ P Q ≤ distance μ P T + distance μ T Q := by
  refine (lpNorm_mono_real ((mem μ P T).add (mem μ T Q)) ?_).trans
    (lpNorm_add_le (mem μ P T) (by norm_num))
  intro ω
  rw [Real.norm_of_nonneg (variation_nonneg _ _)]
  exact Recovery.Layer.Match.Draw.variation_triangle (P.law ω) (T.law ω) (Q.law ω)

theorem distance_mean (h : (∫ ω, Variation (signed P Q) ω ∂μ.toMeasure) ≤ B) :
    distance μ P Q ≤ Real.sqrt (2*B) := by
  rw [distance_eq]
  refine Real.sqrt_le_sqrt ((integral_mono_of_nonneg
    (.of_forall fun _ => sq_nonneg _) ((discrepancy_integrable μ P Q).const_mul 2)
    (.of_forall fun ω => ?_)).trans ?_)
  · rw [sq]
    exact mul_le_mul_of_nonneg_right (discrepancy _ _) (variation_nonneg _ _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h zero_le_two

theorem distance_mul {U V : Reader A}
    (h : (∫ ω, Variation (signed U V) ω ^ 2 ∂μ.toMeasure) ≤
      (∫ ω, Variation (signed P Q) ω ^ 2 ∂μ.toMeasure) * θ) :
    distance μ U V ≤ Real.sqrt θ * distance μ P Q := by
  rw [distance_eq,distance_eq,mul_comm (Real.sqrt θ),← Real.sqrt_mul
    (integral_nonneg fun _ => sq_nonneg _)]
  exact Real.sqrt_le_sqrt h

theorem distance_rebase (hg : 0 < gain μ) (c : Spacing) (P Q : Reader A) :
    distance (normalizedLaw μ) (rebase μ c P) (rebase μ c Q) =
      distance (μ.map fun ω => c.val • ω) P Q := by
  rw [distance_eq,distance_eq]
  exact congrArg Real.sqrt (Letter.Packet.Field.Radial.normed_sq c hg (measurable P Q))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval
end
