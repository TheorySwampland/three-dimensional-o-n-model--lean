module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block

/-! The label coefficients are uniformly bounded by the test norm and the regularizer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Matrix
open scoped Matrix.Norms.L2Operator

variable {X U I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]

theorem norm_clampCoefficient_le {m : U → X → ℝ}
    (hm : ∀ u x, 0 ≤ m u x) (hs : ∀ u, ∑ x, m u x ≤ 1)
    (a : X × U → I) {r : ℝ} (hr : 0 < r) {T : U → Matrix X X ℂ} {C : ℝ}
    (hT : ∀ u, ‖T u‖ ≤ C) (u : U) (i j : I) :
    ‖clampCoefficient m a r T u i j‖ ≤ C / r / r := by
  let b (x : X) := a (x,u)
  let W := (Clamp.wave (m u) b).map Complex.ofReal
  let v (k : I) : EuclideanSpace ℂ X := WithLp.toLp 2 fun x => W x k
  let L : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := X) (T u)
  have hv (k : I) : ‖v k‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.norm_sq_eq,one_pow]
    refine (Finset.sum_le_sum fun x _ => ?_).trans (hs u)
    change ‖W x k‖ ^ 2 ≤ m u x
    simp only [W,Matrix.map_apply,Clamp.wave_apply,Complex.norm_real]
    by_cases h : b x = k
    · simp [h,Real.sq_sqrt (hm u x)]
    · simpa [h] using hm u x
  have hentry : (Wᵀ * T u * W) i j = inner ℂ (v i) (L (v j)) := by
    rw [Matrix.mul_assoc]
    simp only [PiLp.inner_apply,RCLike.inner_apply,L,ofLp_toEuclideanCLM,v,
      Matrix.mulVec_apply_eq_sum,Matrix.mul_apply,Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [W,mul_comm]
  have hC : 0 ≤ C := (norm_nonneg (T u)).trans (hT u)
  have hz : ‖(Wᵀ * T u * W) i j‖ ≤ C := by
    rw [hentry]
    apply (norm_inner_le_norm _ _).trans
    calc
      ‖v i‖ * ‖L (v j)‖ ≤ ‖L (v j)‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hv i) (norm_nonneg (L (v j)))
      _ ≤ ‖T u‖ * ‖v j‖ := by
        simpa only [L,l2_opNorm_toEuclideanCLM] using L.le_opNorm (v j)
      _ ≤ ‖T u‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hv j) (norm_nonneg (T u))
      _ ≤ C := hT u
  let d (k : I) := Clamp.mass (m u) b k + r
  have hd (k : I) : r ≤ d k := le_add_of_nonneg_left (Clamp.mass_nonneg (hm u) b k)
  have hp (k : I) : 0 < d k := hr.trans_le (hd k)
  change ‖(Wᵀ * T u * W) i j / (d i : ℂ) / (d j : ℂ)‖ ≤ C / r / r
  rw [norm_div,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (hp i).le,Real.norm_of_nonneg (hp j).le]
  calc
    _ ≤ C / d i / d j :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hz (hp i).le) (hp j).le
    _ ≤ C / r / d j :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hC hr (hd i)) (hp j).le
    _ ≤ C / r / r := div_le_div_of_nonneg_left (div_nonneg hC hr.le) hr (hd j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
