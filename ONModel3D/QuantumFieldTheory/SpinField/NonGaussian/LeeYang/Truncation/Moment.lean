module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Walk

/-! Read the characteristic coefficients and the inserted coefficients on the same sequence of hyperbolic approximations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

open MvPolynomial (affineLineRestriction)
variable {J : Type*} [Fintype J] {N : ℕ+} {i : Fin N}
  {P : MvPolynomial (Axis J N) ℝ} {e w x : Axis J N → ℝ}

open MeasureTheory
variable {l : List (Axis J N → ℝ)} {H : (J → Spin N) → ℝ}
    {F : ℕ → MvPolynomial (Axis J N) ℝ} {W : (J → Spin N) → ℂ} {M : ℝ}

def tags (i : Fin N) (l : List (Axis J N → ℝ)) (σ : J → Spin N) :=
  (l.map (fun v => signal i v σ)).prod

theorem continuous_tags (i : Fin N) (l : List (Axis J N → ℝ)) : Continuous (tags i l) := by
  induction l with
  | nil => exact continuous_const
  | cons v l ih => exact (continuous_signal _ _).mul ih

theorem reads_tags (hr : Reads i x F W M) (hl : ∀ v ∈ l, v none = 0) :
    ∃ B, Reads i x (fun j => applyList l (F j)) (fun σ => tags i l σ * W σ) B := by
  induction l with
  | nil => exact ⟨M,by simpa [applyList,tags] using hr⟩
  | cons v l ih =>
    obtain ⟨B,h⟩ := ih (fun u hu => hl u (List.mem_cons_of_mem v hu))
    exact ⟨_,by simpa only [tags,List.map_cons,List.prod_cons,mul_assoc,applyList] using
      h.differentiate (hl v (List.mem_cons_self ..))⟩

def sectionCoeff (H : (J → Spin N) → ℝ) (i : Fin N) (e : Axis J N → ℝ)
    (l : List (Axis J N → ℝ)) (n : ℕ) :=
  mean H (fun σ => (signal i e σ ^ n * tags i l σ).re) / n.factorial

theorem tendsto_section (hc : Continuous H)
    (hr : Reads i x F (fun σ => (Real.exp (H σ) : ℂ)) M)
    (he : e none = 0) (hl : ∀ v ∈ l, v none = 0) :
    Tendsto (fun j => Pole.along x e (MvPolynomial.eval x (F j))⁻¹ (applyList l (F j)))
      atTop (𝓝 (sectionCoeff H i e l)) := by
  have hL := (partition_pos hc).ne'
  have hB : Tendsto (fun j => MvPolynomial.eval x (F j)) atTop (𝓝 (partition H)) := by
    have hh := (Complex.continuous_re.tendsto _).comp hr.tendsto
    simpa only [Function.comp_def,integral_complex_ofReal,Complex.ofReal_re,partition] using hh
  refine tendsto_pi_nhds.mpr fun n => ?_
  obtain ⟨_,ha⟩ := reads_tags hr hl
  obtain ⟨_,hb⟩ := reads_power ha he n
  have ht := (Complex.continuous_re.tendsto _).comp hb.tendsto
  have hz := integral_re (hb.1.integrable_of_hasCompactSupport (μ := prior J N) (.of_compactSpace _))
  simp only [RCLike.re_to_complex] at hz
  rw [← hz] at ht
  simp only [Function.comp_def,Complex.ofReal_re,← mul_assoc,Complex.mul_re,
    Complex.ofReal_im,mul_zero,sub_zero] at ht
  simp only [sectionCoeff,mean,Complex.mul_re]
  refine ((ht.div hB hL).div_const (n.factorial:ℝ)).congr ?_
  intro j
  rw [Pi.div_apply,Pole.along,coeff_C_mul,← coeff_line]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [div_right_comm,mul_div_cancel_left₀ _ hn,div_eq_inv_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end
