module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Eraser

/-! # Square of the variation controlled by local information

There are two independent choices of comparison. The deletion
comparison uses the same surviving signal, and the boundary comparison
changes both priors to their true exterior conditional laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Distance

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open scoped ENNReal

open Chain.Table

theorem square_le {d : ℝ} {H : ℝ≥0∞} (hd : 0 ≤ d)
    (h : ∀ t : ℝ, 0 ≤ t → H ≤ ENNReal.ofReal (t^2 / 2) → d ≤ t) :
    ENNReal.ofReal (d^2) ≤ 2 * H := by
  by_cases hH : H = ⊤
  · simp [hH]
  have hp : 0 ≤ 2 * H.toReal := by positivity
  have hc : d ≤ Real.sqrt (2 * H.toReal) := by
    apply h _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hp, mul_div_cancel_left₀ _ two_ne_zero, ENNReal.ofReal_toReal hH]
  have hs := (sq_le_sq₀ hd (Real.sqrt_nonneg _)).mpr hc
  rw [Real.sq_sqrt hp] at hs
  refine (ENNReal.ofReal_le_ofReal hs).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),ENNReal.ofReal_toReal hH]
  norm_num

theorem pair_le {a b d : ℝ} {H J : ℝ≥0∞} (hd : 0 ≤ d) (he : d ≤ a+b)
    (h : ENNReal.ofReal (a^2) ≤ 2 * H) (k : ENNReal.ofReal (b^2) ≤ 2 * J) :
    ENNReal.ofReal (d^2) ≤ 4 * (H+J) := by
  have hp : d^2 ≤ 2 * (a^2 + b^2) :=
    (pow_le_pow_left₀ hd he 2).trans (by nlinarith [sq_nonneg (a-b)])
  refine (ENNReal.ofReal_le_ofReal hp).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),ENNReal.ofReal_ofNat]
  refine (mul_le_mul_of_nonneg_left (add_le_add h k) bot_le).trans_eq ?_
  ring

variable {I K : Type} [Fintype I] [Fintype K]
    {S : I × Fin 2 → Observable} {V : I → Axis → Fin 2 → Observable}
    {T : K × Fin 2 → Observable} {W : K → Axis → Fin 2 → Observable}

def information (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I)
    (hS : ∀ i, Measurable (S i)) (hV : ∀ i b j, Measurable (V i b j))
    (hT : ∀ i, Measurable (T i)) (hW : ∀ i b j, Measurable (W i b j))
    (j : K) (b : Axis) : ℝ≥0∞ :=
  min (2 * eraseInformation ν e hS hV hT hW j b)
    (4 * (boundaryInformation ν r hS hV (e (some j)) b + boundaryInformation ν r hT hW j b))

theorem square_change_le (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I)
    (hS : ∀ i, Measurable (S i)) (hV : ∀ i b j, Measurable (V i b j))
    (hT : ∀ i, Measurable (T i)) (hW : ∀ i b j, Measurable (W i b j))
    (j : K) (b : Axis) (he : ∀ c, S (e (some j),c) = T (j,c)) :
    ENNReal.ofReal (changeDistance ν r e S V T W j b ^ 2) ≤
      information ν r e hS hV hT hW j b := by
  have h := change_nonneg ν r e S V T W j b
  refine le_min (square_le h ?_) (pair_le (a := boundaryDistance ν r S V (e (some j)) b)
    (b := boundaryDistance ν r T W j b) h (min_le_right _ _) ?_ ?_)
  · intro d hd hk
    exact (min_le_left _ _).trans (eraseDistance_le ν e hS hV hT hW j b he hd hk)
  · exact square_le (integral_nonneg fun _ => tvDist_nonneg)
      (fun _ => boundaryDistance_le ν r hS hV (e (some j)) b)
  · exact square_le (integral_nonneg fun _ => tvDist_nonneg)
      (fun _ => boundaryDistance_le ν r hT hW j b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Distance
end
