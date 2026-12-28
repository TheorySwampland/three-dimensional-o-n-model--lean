module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Lower

/-! # Linear control of one inserted density against a finite product -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {s : ℕ} {i j : Site} {I J : Finset Site} {A B : ℝ}

namespace Field

/-- Combining an exponential comparison and a uniform comparison
loses just the latter constant in the linear estimate. -/
theorem linearize {x y t B : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ≤ Real.exp t * y)
    (hb : x ≤ B * y) : x ≤ (1 + t * B) * y := by
  have he : (1-t) * x ≤ y := calc
    (1 - t) * x ≤ Real.exp (-t) * x := mul_le_mul_of_nonneg_right
      (by simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-t)) hx
    _ ≤ Real.exp (-t) * (Real.exp t * y) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = y := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  linarith only [mul_le_mul_of_nonneg_left hb ht, he]

/-- The uniform transverse response can be summed with a distinct
coefficient on each block. -/
theorem uniformCross_insert (hi : i ∉ J)
    (h : ∀ j : Site, i ≠ j → ∀ Ω, Angle.UniformCross Ω (block s i) (block s j)
      (A / (1 + ‖i - j‖))) (Ω : Finset Site) :
    Angle.UniformCross Ω (({i} : Finset Site).biUnion (block s)) (J.biUnion (block s))
      (A * ∑ j ∈ J, (1 + ‖i - j‖)⁻¹) := by
  intro t ht
  let U := fun j : ↥J => block s j.val
  have hU (j : ↥J) : U j ⊆ J.biUnion (block s) :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨j.val, j.property, hx⟩
  have hJ : ∀ x ∈ J.biUnion (block s), ∃ j, x ∈ U j := by
    intro x hx
    obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp hx
    exact ⟨⟨j, hj⟩, hu⟩
  rw [Finset.singleton_biUnion, Finset.mul_sum, Finset.sum_subtype J (p := fun j => j ∈ J)
    (fun _ => .rfl)]
  apply (Angle.latticeCross_cover U ht.le hU hJ).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← div_eq_mul_inv]
  exact h j.val (fun he => hi (he.symm ▸ j.property)) Ω t ht

theorem one_more (hν : IsFreeBoundaryState betaChi ν) (hs : 1 ≤ s)
    (hi : i ∉ J) (hb : PinBounded ν B) (hA : 0 < A)
    (h : ∀ j : Site, i ≠ j → ∀ Ω, Angle.UniformCross Ω (block s i) (block s j)
      (A / (1 + ‖i - j‖))) :
    (∫ σ, H ν s i σ * ∏ j ∈ J, H ν s j σ ∂ν.toMeasure) ≤
      (1 + (2 * A * B) * ∑ j ∈ J, (1 + ‖i - j‖)⁻¹) *
        ∫ σ, ∏ j ∈ J, H ν s j σ ∂ν.toMeasure := by
  have hp (j : Site) (σ) : 0 ≤ H ν s j σ := (pin_pos _ _ _ _ _ _).le
  have hd : Disjoint ({i} : Finset Site) J := Finset.disjoint_singleton_left.mpr hi
  have he := joint_le_product hν hs hd (uniformCross_insert hi h)
  have hmean : (∫ σ, H ν s i σ ∂ν.toMeasure) = 1 := integral_pin _ _ _ _ _
  simp only [Finset.prod_singleton, hmean, mul_one] at he
  have hk : (∫ σ, H ν s i σ * ∏ j ∈ J, H ν s j σ ∂ν.toMeasure) ≤
      B * ∫ σ, ∏ j ∈ J, H ν s j σ ∂ν.toMeasure := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun σ =>
      mul_nonneg (hp i σ) (Finset.prod_nonneg fun j _ => hp j σ)) ?_ ?_
    · exact (continuous_const.mul (continuous_finsetProd J fun j _ =>
        continuous_pin ν s (center s j) (block s j) 1)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    · exact ae_of_all _ fun σ => mul_le_mul_of_nonneg_right
        (hb s hs _ _ (by exact le_rfl) 1 σ) (Finset.prod_nonneg fun j _ => hp j σ)
  have hx := linearize (integral_nonneg fun σ => mul_nonneg (hp i σ)
    (Finset.prod_nonneg fun j _ => hp j σ)) (by positivity) he hk
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hx

end Field

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
