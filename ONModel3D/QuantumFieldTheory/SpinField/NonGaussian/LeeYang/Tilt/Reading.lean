module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Line
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Read a tilted sequence at any real base point. The derivatives at the original point grow by one geometric factor per insertion, so the full Taylor series passes to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt

open Filter MeasureTheory
open scoped Topology
open StatisticalMechanics.LeeYang
open MvPolynomial (affineLineRestriction)
variable {J : Type*} [Fintype J] {N : ℕ+} {i : Fin N} {x v : Axis J N → ℝ}
  {P Q : ℕ → MvPolynomial (Axis J N) ℝ} {W V : (J → Spin N) → ℂ} {M B : ℝ}

theorem integrable {F : (J → Spin N) → ℂ} (hF : Continuous F) : Integrable F (prior J N) :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem reads_add (h : Reads i x P W M) (g : Reads i x Q V B) :
    Reads i x (fun m => P m+Q m) (fun σ => W σ+V σ) (M+B) := by
  refine ⟨h.1.add g.1,add_nonneg h.2.1 g.2.1,fun l => ?_⟩
  have hi : Integrable (fun σ => marks i l σ * W σ) (prior J N) :=
    integrable ((continuous_marks i l).mul h.1)
  have hj : Integrable (fun σ => marks i l σ * V σ) (prior J N) :=
    integrable ((continuous_marks i l).mul g.1)
  simp only [mixed_add,map_add,Complex.ofReal_add,mul_add]
  rw [integral_add hi hj]
  exact ⟨fun m => (norm_add_le _ _).trans (add_le_add ((h.2.2 l).1 m) ((g.2.2 l).1 m)),
    (h.2.2 l).2.add (g.2.2 l).2⟩

/-- The factor read by a quadratic tilt in the direction v. -/
def factor (i : Fin N) (v : Axis J N → ℝ) (σ : J → Spin N) : ℂ := 1 - signal i v σ ^ 2

theorem continuous_factor (i : Fin N) (v : Axis J N → ℝ) : Continuous (factor i v) :=
  continuous_const.sub ((continuous_signal i v).pow 2)

theorem reads_tilt (h : Reads i x P W M) (hx : x none = 1) (hv : v none = 0) :
    Reads i x (fun m => tilt v (P m)) (fun σ => factor i v σ * W σ)
      (M + M * (mass v)^2) := by
  have hh := reads_add h ((h.twice hv).lift hx)
  have he (σ : J → Spin N) : factor i v σ * W σ = W σ + -(signal i v σ ^ 2 * W σ) := by
    rw [factor]; ring
  simp_rw [he]
  exact hh

def factors (i : Fin N) (l : List (Axis J N → ℝ)) (σ : J → Spin N) : ℂ :=
  (l.map fun v => factor i v σ).prod

theorem continuous_factors (i : Fin N) (l : List (Axis J N → ℝ)) :
    Continuous (factors i l) := by
  induction l with
  | nil => exact continuous_const
  | cons v l ih => exact (continuous_factor i v).mul ih

theorem reads_tilts (h : Reads i x P W M) (hx : x none = 1) {l : List (Axis J N → ℝ)}
    (hl : ∀ v ∈ l, v none = 0) :
    ∃ B, Reads i x (fun m => tilts l (P m)) (fun σ => factors i l σ * W σ) B := by
  induction l with
  | nil => exact ⟨M,by simpa [tilts,factors] using h⟩
  | cons v l ih =>
    obtain ⟨B,hB⟩ := ih fun u hu => hl u (List.mem_cons_of_mem v hu)
    exact ⟨_,by simpa only [factors,List.map_cons,List.prod_cons,mul_assoc,tilts,
      List.foldr_cons] using reads_tilt hB hx (hl v (List.mem_cons_self ..))⟩

theorem reads_iterate (h : Reads i x P W M) (hv : v none = 0) (n : ℕ) :
    Reads i x (fun m => (dir v)^[n] (P m)) (fun σ => signal i v σ ^ n * W σ)
      ((mass v)^n * M) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simpa only [Function.iterate_succ_apply',pow_succ',mul_assoc] using ih.differentiate hv

theorem taylor (p : MvPolynomial (Axis J N) ℝ) (x v : Axis J N → ℝ) :
    (MvPolynomial.eval (x+v) p : ℂ) =
      ∑' n : ℕ, (MvPolynomial.eval x ((dir v)^[n] p) : ℂ) / n.factorial := by
  let r := affineLineRestriction x v p
  have hc (n : ℕ) : (MvPolynomial.eval x ((dir v)^[n] p) : ℂ) / n.factorial = (r.coeff n : ℂ) := by
    rw [← LeeYang.coeff_line,Complex.ofReal_mul,Complex.ofReal_natCast,
      mul_div_cancel_left₀ _ (by exact_mod_cast n.factorial_ne_zero)]
  simp_rw [hc]
  rw [tsum_eq_sum (s := Finset.range (r.natDegree+1)) fun n hn => by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn),Complex.ofReal_zero]]
  have hh := line_eval p x v 1
  rw [one_smul] at hh
  rw [← hh,Polynomial.eval_eq_sum_range]
  simp [r]

/-- The approximants read the shifted source exactly in the limit. -/
theorem tendsto_shift (h : Reads i x P W M) (hv : v none = 0) :
    Tendsto (fun m => (MvPolynomial.eval (x+v) (P m) : ℂ)) atTop
      (𝓝 (∫ σ, Complex.exp (signal i v σ) * W σ ∂prior J N)) := by
  have hs : HasSum (fun n : ℕ => (∫ σ, signal i v σ ^ n * W σ ∂prior J N) / n.factorial)
      (∫ σ, Complex.exp (signal i v σ) * W σ ∂prior J N) := by
    have hh := hasSum_integral_of_dominated_convergence (μ := prior J N)
      (F := fun (n : ℕ) σ => signal i v σ ^ n / n.factorial * W σ)
      (f := fun σ => Complex.exp (signal i v σ) * W σ)
      (fun n σ => ‖signal i v σ‖^n / n.factorial * ‖W σ‖)
      (fun n => ((((continuous_signal i v).pow n).div_const _).mul h.1).aestronglyMeasurable)
      (fun n => .of_forall fun σ => by simp)
      (.of_forall fun σ => (Real.summable_pow_div_factorial _).mul_right _)
      (by
        have he (t : ℝ) : ∑' n : ℕ, t^n / n.factorial = Real.exp t := by
          rw [Real.exp_eq_exp_ℝ]
          exact (NormedSpace.expSeries_div_hasSum_exp t).tsum_eq
        simp_rw [tsum_mul_right,he]
        exact ((Real.continuous_exp.comp (continuous_signal i v).norm).mul
          h.1.norm).integrable_of_hasCompactSupport (.of_compactSpace _))
      (.of_forall fun σ => (by
        rw [Complex.exp_eq_exp_ℂ]
        exact (NormedSpace.expSeries_div_hasSum_exp (signal i v σ)).mul_right _))
    refine hh.congr_fun fun n => ?_
    rw [← integral_div]
    exact integral_congr_ae (.of_forall fun σ => by ring)
  rw [← hs.tsum_eq]
  simp_rw [taylor]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun n : ℕ => (mass v)^n / n.factorial * M)
    ((Real.summable_pow_div_factorial _).mul_right _) (fun n => ?_)
    (.of_forall fun m n => ?_)
  · exact ((reads_iterate h hv n).tendsto).div_const _
  · have hb := ((reads_iterate h hv n).2.2 []).1 m
    simp only [mixed] at hb
    rw [norm_div,Complex.norm_natCast,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hb (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt
end
