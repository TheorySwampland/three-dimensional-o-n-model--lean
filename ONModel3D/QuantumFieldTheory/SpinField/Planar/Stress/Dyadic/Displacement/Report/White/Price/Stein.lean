module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Tame

/-!
# One-coordinate Gaussian integration by parts by translating the density
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price

open Filter MeasureTheory ProbabilityTheory
open Gaussian (Table law likelihood)
open scoped Topology

variable {I : Type} [Fintype I] {K : Set ℝ} {F G : ℝ → Table I → ℝ} {a b t : ℝ}

open Set

def interval : Set ℝ := Icc (-1) 1

theorem compact_interval : IsCompact interval := isCompact_Icc

theorem zero_interval : interval ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) zero_lt_one

theorem Tame.freeze (hf : Tame K F) (ht : t ∈ K) :
    Tame interval (fun _ z => F t z) := by
  obtain ⟨C,hC,h⟩ := hf.bound
  exact ⟨fun _ _ => hf.measurable t ht,C,hC, fun _ _ => h t ht⟩

theorem Tame.shift (hf : Tame K F) (ht : t ∈ K) (v : Table I) :
    Tame interval (fun s z => F t (z + s • v)) := by
  obtain ⟨C,hC,h⟩ := hf.bound
  refine ⟨fun s _ => (hf.measurable t ht).comp (measurable_id.add measurable_const),
    C*(1+‖v‖),by positivity,fun s hs z => ?_⟩
  have h₁ : ‖s • v‖ ≤ ‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr hs)
  refine (h t ht _).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  linarith only [h₁,norm_add_le z (s • v),mul_nonneg (norm_nonneg v) (norm_nonneg z)]

variable [DecidableEq I]

def axis (i : I) : Table I := Pi.single i 1

omit [Fintype I] in
theorem axis_self (i : I) : axis i i = 1 := Pi.single_eq_same _ _

theorem axis_like (i : I) (s : ℝ) (z : Table I) :
    likelihood (s • axis i) z = Real.exp (s*z i - s^2/2) := by
  simp only [likelihood,smul_dotProduct,dotProduct_smul,smul_eq_mul,axis,
    single_dotProduct,one_mul,Pi.single_eq_same,mul_one,sq]

theorem tilted (i : I) : Tame interval (fun s z => likelihood (s • axis i) z) := by
  refine ⟨fun _ _ => Gaussian.likelihood_measurable _,1,zero_le_one,fun s hs z => ?_⟩
  rw [axis_like, abs_of_pos (Real.exp_pos _),major,one_mul,Real.exp_le_exp]
  have h₁ : s * z i ≤ ‖z‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hs)).trans
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i)
  linarith only [h₁,sq_nonneg s]

theorem tilt_derivative (i : I) (z : Table I) (s : ℝ) :
    HasDerivAt (fun u => likelihood (u • axis i) z)
      ((z i-s) * likelihood (s • axis i) z) s := by
  simp only [axis_like]
  convert ((((hasDerivAt_id' s).mul_const (z i)).sub
    (((hasDerivAt_id' s).pow 2).div_const 2)).exp) using 1
  simp only [Pi.sub_apply,Pi.pow_apply]
  ring

theorem stein (hf : Tame K F) (hg : Tame K G) (ht : t ∈ K) (i : I)
    (hd : ∀ (z : Table I) (s : ℝ), HasDerivAt (fun u : ℝ => F t (z + u • axis i))
      (G t (z + s • axis i)) s) :
    (∫ z, z i * F t z ∂law I) = ∫ z, G t z ∂law I := by
  have ht' := hf.freeze ht
  have hu : Tame interval (fun s (_ : Table I) => s) :=
    Tame.scalar compact_interval continuous_id.continuousOn
  have hv := (Tame.coord interval i).sub hu
  have hl := ((tilted i).mul ht').derivative ((hv.mul (tilted i)).mul ht') zero_interval
    (fun s _ z => (tilt_derivative i z s).mul_const (F t z))
  have hr := (hf.shift ht (axis i)).derivative (hg.shift ht (axis i)) zero_interval
    (fun s _ z => hd z s)
  have he (s : ℝ) := Gaussian.likelihood_read (s • axis i) (hf.measurable t ht)
  simp_rw [he] at hl
  rw [show (∫ z, (z i - (0:ℝ)) * likelihood ((0:ℝ) • axis i) z * F t z ∂law I) =
      ∫ z, z i * F t z ∂law I by simp [likelihood]] at hl
  simp only [zero_smul,add_zero] at hr
  exact hl.unique hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end
