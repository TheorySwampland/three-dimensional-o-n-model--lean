module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Unit
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-!
# Summing the cost of a local addition to the field
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {Ω : Finset Site}

open LayerBridge.Twist (graphWeight)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ} {A B : ℝ}
    {H G : Site → ℝ} {x : Site}

private theorem count (Ω : Finset Site) (x : Site) (hs : 0 < s) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∑ _ ∈ region Ω (move x (box s)), B * A / (s : ℝ)^3) ≤ 27 * B * A := by
  have hp : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hc : ((box s).card : ℝ) ≤ 27 * (s : ℝ)^3 := by
    have hc : (box s).card ≤ 27 * s^3 := by
      rw [PhaseDiagram.Pressure.box_card, show (27 : ℕ) = 3^3 from rfl, ← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    exact_mod_cast hc
  refine (region_sum Ω (move x (box s)) (fun _ => B * A / (s : ℝ)^3)
    (fun _ => by positivity)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, move, Finset.card_map]
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ B * A / (s : ℝ)^3)).trans_eq ?_
  field_simp

theorem partition_bound {E : Type} [Fintype E] (u v : E → ↥Ω) (L : E → ℝ)
    (hν : IsFreeBoundaryState betaChi ν) (hs : 0 < s) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hH : 0 ≤ H) (hG : 0 ≤ G) (hsupp : ∀ y ∉ move x (box s), G y = 0)
    (hb : ∀ y ∈ move x (box s), H y + G y ≤ B / Report.unit ν s)
    (hm : ∀ i : ↥Ω, i.val ∈ move x (box s) →
      m (graphWeight u v L) (H + G) i ≤ A * Report.unit ν s / (s : ℝ)^3) :
    Z (graphWeight u v L) (H+G) ≤ Real.exp (27 * B * A) * Z (graphWeight u v L) H := by
  have hp : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hu := Report.unit_pos hν hs
  apply comparison
  simp only [Pi.add_apply, add_sub_cancel_left]
  refine le_trans ?_ (count Ω x hs hA hB)
  rw [region, Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i.val ∈ move x (box s)
  · rw [ite_eq_left hi]
    have hg : G i.val ≤ B / Report.unit ν s :=
      (le_add_of_nonneg_left (hH i.val)).trans (hb i.val hi)
    exact (mul_le_mul_of_nonneg_left (hm i hi) (hG _)).trans
      ((mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ A * Report.unit ν s / (s : ℝ)^3)).trans_eq
        (by field_simp))
  rw [ite_eq_right hi, hsupp _ hi, zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose
end
