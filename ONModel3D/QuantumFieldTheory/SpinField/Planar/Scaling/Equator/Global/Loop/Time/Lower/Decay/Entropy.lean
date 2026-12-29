module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Decay.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Cut
public import UniqueCFT.Entropy.Mutual.Product
public import UniqueCFT.Entropy.MatrixTraceRestriction

/-! A fixed unit interval of Kosaki resolvent parameters pays for
the square of a contraction's expectation difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Decay

open Matrix MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Cut
open scoped Matrix.Norms.L2Operator Kronecker

variable {K I J : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]

omit [DecidableEq K] in
private theorem trace_transpose_test {ρ : Matrix K K ℝ} (hρ : ρ.PosSemidef) (H : Matrix K K ℝ) :
    (ρ * Hᵀ).trace = (ρ * H).trace := by
  rw [← trace_transpose,transpose_mul,transpose_transpose,
    show ρᵀ = ρ by simpa only [conjTranspose_eq_transpose_of_trivial] using hρ.isHermitian.eq,
    trace_mul_comm]

private theorem trace_square_bound {ρ H : Matrix K K ℝ} (hρ : ρ.PosSemidef)
    (hr : ρ.trace = 1) (hH : ‖H‖ ≤ 1) :
    (ρ * (Hᵀ * H)).trace ≤ 1 := by
  have hp : (Hᵀ * H).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self H
  have hn : ‖Hᵀ * H‖ ≤ 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose_mul_self,← sq]
    exact (sq_le_one_iff₀ (norm_nonneg _)).mpr hH
  have h := positive hρ (below hp hn)
  rwa [one_smul,Matrix.mul_sub,Matrix.mul_one,trace_sub,hr,sub_nonneg] at h

private theorem value_square {ρ σ H : Matrix K K ℝ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hr : ρ.trace = 1) (hs : σ.trace = 1) (hH : ‖H‖ ≤ 1) {t : ℝ} (ht : t ∈ Ioo 1 2) :
    ((ρ * H).trace - (σ * H).trace)^2/27 ≤ value ρ σ t - 1/(1+t) := by
  let c := 1/(1+t)
  let d := (ρ * H).trace - (σ * H).trace
  let a := d/9
  have hpos : 0 < t := zero_lt_one.trans ht.1
  have hc : (1+t)*c = 1 := by
    dsimp only [c]
    rw [mul_one_div_cancel (by positivity : 1+t ≠ 0)]
  have hc' : 1/3 ≤ c := by
    dsimp only [c]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith only [ht.2])
  have h₁ := trace_square_bound hρ hr hH
  have h₂ := trace_square_bound hσ hs (H := Hᵀ) (by
    rwa [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose])
  rw [transpose_transpose] at h₂
  have hb : t * (ρ * (Hᵀ * H)).trace + (σ * (H * Hᵀ)).trace ≤ 3 := by
    have h₃ := mul_le_mul_of_nonneg_left h₁ hpos.le
    linarith only [h₂,h₃,ht.2]
  let T : Matrix K K ℝ := c • 1 + a • H
  have he : objective ρ σ t T - c =
      2*c*a*d - a^2 * (t * (ρ * (Hᵀ*H)).trace + (σ * (H*Hᵀ)).trace) := by
    simp only [objective,T,transpose_add,transpose_smul,transpose_one,
      Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,
      trace_add,trace_smul,smul_eq_mul,hr,hs,trace_transpose_test hρ,trace_transpose_test hσ]
    dsimp only [d]
    have htc : t*c = 1-c := by nlinarith only [hc]
    calc
      _ = c*((1+t)*c-1)*(-1) +
          2*a*((1-t*c)*(ρ * H).trace-c*(σ * H).trace) -
          a^2*(t*(ρ * (Hᵀ*H)).trace+(σ * (H*Hᵀ)).trace) := by ring
      _ = _ := by rw [hc,htc]; ring
  have hm := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
  have hl := mul_le_mul_of_nonneg_right hc' (sq_nonneg d)
  have hv := objective_le_value hρ hσ hpos T
  change d^2/27 ≤ value ρ σ t - c
  have hgrade : 2*c*a*d - 3*a^2 ≥ d^2/27 := by
    dsimp only [a]
    nlinarith only [hl]
  linarith only [he,hm,hv,hgrade]

theorem information_square (ρ : Matrix (I × J) (I × J) ℝ) (hρ : ρ.PosSemidef)
    (hr : ρ.trace = 1) (H : Matrix (I × J) (I × J) ℝ) (hH : ‖H‖ ≤ 1) :
    ((ρ * H).trace - (Mutual.product ρ * H).trace)^2/27 ≤ Mutual.info ρ := by
  let σ := Mutual.product ρ
  let b := ((ρ * H).trace - (σ * H).trace)^2/27
  have hσ := Mutual.product_posSemidef hρ
  have hs := Mutual.trace_product hr
  have hi := Mutual.integrableOn_product hρ hr
  let f (t : ℝ) := value ρ σ t - 1/(1+t)
  have hp : Ioo (1:ℝ) 2 ⊆ Ioi 0 := fun _ ht => zero_lt_one.trans ht.1
  have he : IntegrableOn (fun _ : ℝ => b) (Ioo 1 2) :=
    integrableOn_const (by simp) (by simp)
  have hb := setIntegral_mono_on he (hi.mono_set hp) measurableSet_Ioo
    (fun _ ht => value_square hρ hσ hr hs hH ht)
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] f :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => sub_nonneg.mpr (value_ge hρ hσ hr hs ht)
  have hl := setIntegral_mono_set hi hnon hp.eventuallySubset
  change b ≤ Mutual.info ρ
  rw [Mutual.info_eq_relativeEntropy hρ hr,relativeEntropy]
  calc
    b = ∫ _ in Ioo (1:ℝ) 2, b := by rw [setIntegral_const,Real.volume_real_Ioo]; norm_num
    _ ≤ ∫ t in Ioo (1:ℝ) 2, f t := hb
    _ ≤ ∫ t in Ioi (0:ℝ), f t := hl

theorem norm_tensor (X : Matrix I I ℝ) (Y : Matrix J J ℝ) :
    ‖X ⊗ₖ Y‖ ≤ ‖X‖ * ‖Y‖ := by
  have h₁ : ‖X ⊗ₖ (1 : Matrix J J ℝ)‖ ≤ ‖X‖ :=
    Mutual.norm_lift_le (Equiv.refl (I × J)) X
  have h₂ : ‖(1 : Matrix I I ℝ) ⊗ₖ Y‖ ≤ ‖Y‖ := by
    have he : Matrix.reindex (Equiv.prodComm I J).symm (Equiv.prodComm I J).symm
        (Y ⊗ₖ (1 : Matrix I I ℝ)) = (1 : Matrix I I ℝ) ⊗ₖ Y := by
      ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
      simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,Equiv.prodComm_apply,
        Matrix.kroneckerMap_apply,Prod.swap_prod_mk,mul_comm]
    rw [← he]
    exact Mutual.norm_lift_le (Equiv.prodComm I J) Y
  rw [← show (X ⊗ₖ (1 : Matrix J J ℝ)) * ((1 : Matrix I I ℝ) ⊗ₖ Y) = X ⊗ₖ Y by
    rw [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]]
  exact (l2_opNorm_mul ..).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (norm_nonneg _))

theorem real_of_information (ρ : Matrix (I × J) (I × J) ℝ) (hρ : ρ.PosSemidef)
    (hr : ρ.trace = 1) {ε : ℝ} (hε : 0 ≤ ε) (hI : Mutual.info ρ ≤ ε^2/27)
    (X : Matrix I I ℝ) (Y : Matrix J J ℝ) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    |realCovariance ρ X Y| ≤ ε := by
  have hn : ‖X ⊗ₖ Y‖ ≤ 1 := (norm_tensor X Y).trans
    ((mul_le_of_le_one_left (norm_nonneg Y) hX).trans hY)
  have hs := (information_square ρ hρ hr (X ⊗ₖ Y) hn).trans hI
  apply (sq_le_sq₀ (abs_nonneg _) hε).mp
  rw [sq_abs,realCovariance]
  linarith only [hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Decay
end
