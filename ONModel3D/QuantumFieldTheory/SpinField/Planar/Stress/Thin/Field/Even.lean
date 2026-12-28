module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Separated

/-! # The even pair and cancellation of its disconnected contribution -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

namespace Field

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ}
    {i j : Site} {S T Ω : Finset Site} {C : ℝ}

theorem paired_finite (hd : Disjoint S T) (h : Angle.UniformCross Ω S T C) :
    marginal (region Ω S ∪ region Ω T) (W Ω)
        (fixAngles (region Ω S) (fun _ => 1) (fun _ => 1)) /
        (p Ω S * p Ω T) +
      marginal (region Ω S ∪ region Ω T) (W Ω)
        (fixAngles (region Ω S) (fun _ => 1) (fun _ => -1)) /
        (p Ω S * p Ω T) ≤
      2 * Real.exp (2 * C ^ 2) := by
  have hp : 0 < p Ω S * p Ω T := mul_pos (p_pos _ _) (p_pos _ _)
  rw [← add_div, div_le_iff₀ hp, mul_assoc, marginal, marginal, ← add_div]
  have hx : ∀ t : ℝ, 0 < t → Angle.cross (Angle.start Ω) (Angle.stop Ω) (fun _ => betaChi)
      (Angle.pinField (region Ω S) t) (Angle.pinField (region Ω T) t) ≤ C := by
    intro t ht
    rw [Angle.pinField_region, Angle.pinField_region]
    exact h t ht
  exact Tube.paired_upper (region_disjoint hd) (fun _ => NonGaussian.Threshold.betaChi_pos.le)
    hx 1

theorem continuous_H (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (i : Site) :
    Continuous (H ν s i) := continuous_pin _ _ _ _ _

theorem continuous_Hπ (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (i : Site) :
    Continuous (Hπ ν s i) := continuous_pin _ _ _ _ _

def sym (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (i : Site)
    (σ : SpinConfiguration 2) : ℝ := H ν s i σ + Hπ ν s i σ

theorem continuous_sym (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (i : Site) :
    Continuous (sym ν s i) := (continuous_H _ _ _).add (continuous_Hπ _ _ _)

theorem integral_sym (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (i : Site) :
    (∫ σ, sym ν s i σ ∂ν.toMeasure) = 2 := by
  unfold sym H Hπ
  rw [integral_add ((continuous_pin _ _ _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_pin _ _ _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_pin, integral_pin, one_add_one_eq_two]

theorem paired (hν : IsFreeBoundaryState betaChi ν) (hs : 1 ≤ s) (hij : i ≠ j)
    (h : ∀ Ω, Angle.UniformCross Ω (block s i) (block s j) C) :
    (∫ σ, H ν s i σ * sym ν s j σ ∂ν.toMeasure) ≤ 2 * Real.exp (2 * C ^ 2) := by
  have hd := outer_pairwise hs hij
  have ht (a : Circle) := tendsto_angled_pair hν hs hs (S := block s i) (T := block s j)
    (by exact le_rfl) (by exact le_rfl) hd 1 a
  simp only [sym, mul_add]
  rw [integral_add (((continuous_H _ _ _).fun_mul (continuous_H _ _ _)).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (((continuous_H _ _ _).fun_mul
      (continuous_Hπ _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact le_of_tendsto ((ht 1).add (ht (-1)))
    (Eventually.of_forall fun m => paired_finite (block_pairwise hs hij) (h (box m)))

theorem sym_product (hν : IsFreeBoundaryState betaChi ν) (s : ℕ) (i j : Site) :
    (∫ σ, sym ν s i σ * sym ν s j σ ∂ν.toMeasure) =
      2 * ∫ σ, H ν s i σ * sym ν s j σ ∂ν.toMeasure := by
  have he : (∫ σ, H ν s i σ * sym ν s j σ ∂ν.toMeasure) =
      ∫ σ, Hπ ν s i σ * sym ν s j σ ∂ν.toMeasure := by
    rw [← (rotate_preserving hν (-1)).integral_comp (rotateConfig _).measurableEmbedding]
    simp only [sym, H_turn hν, Hπ_turn hν, add_comm]
  simp only [show ∀ σ, sym ν s i σ = H ν s i σ + Hπ ν s i σ from fun _ => rfl, add_mul]
  rw [integral_add, ← he, two_mul]
  · exact ((continuous_H _ _ _).mul (continuous_sym _ _ _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · exact ((continuous_Hπ _ _ _).mul (continuous_sym _ _ _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

theorem even_eq (hν : IsFreeBoundaryState betaChi ν) (s : ℕ) (i j : Site) :
    (∫ σ, (sym ν s i σ - 2) * (sym ν s j σ - 2) ∂ν.toMeasure) =
      2 * (∫ σ, H ν s i σ * sym ν s j σ ∂ν.toMeasure) - 4 := by
  have hi (i) := (continuous_sym ν s i).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have hp := ((continuous_sym ν s i).fun_mul (continuous_sym ν s j)).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  simp only [mul_sub, sub_mul]
  rw [integral_sub,
    integral_sub hp ((hi j).const_mul 2), integral_sub ((hi i).mul_const 2) (integrable_const _),
    integral_const_mul, integral_mul_const, sym_product hν, integral_sym, integral_sym]
  simp only [integral_const, probReal_univ, one_smul]
  · ring
  · exact hp.sub ((hi j).const_mul 2)
  · exact ((hi i).mul_const 2).sub (integrable_const _)

end Field

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
