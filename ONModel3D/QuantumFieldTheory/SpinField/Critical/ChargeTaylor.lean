module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeSeries
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Expansion

/-! Extract the first Taylor term of one complex slot. Positivity
is required of the integrated coefficients. The
constant, linear and higher terms are absolutely summable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularCharge

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped ComplexOrder

theorem cexp_series (z : ℂ) :
    HasSum (fun n : ℕ => z^n / (n.factorial:ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

theorem integral_le_cexp {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    {X Y : Ω → ℂ} (hX : Continuous X) (hY : Continuous Y)
    (hm : ∀ n : ℕ, 0 ≤ ∫ η, X η * Y η ^ n ∂ρ) :
    (∫ η, X η * Y η ∂ρ) ≤ ∫ η, X η * Complex.exp (Y η) ∂ρ := by
  let term (n : ℕ) (η : Ω) := X η * (Y η ^ n / (n.factorial:ℂ))
  let major (n : ℕ) (η : Ω) := ‖X η‖ * (‖Y η‖^n / (n.factorial:ℝ))
  have he (η : Ω) : HasSum (fun n => major n η) (‖X η‖ * Real.exp ‖Y η‖) :=
    (exp_series _).mul_left _
  have ht : HasSum (fun n => ∫ η, term n η ∂ρ)
      (∫ η, X η * Complex.exp (Y η) ∂ρ) := by
    refine hasSum_integral_of_dominated_convergence major
      (fun n => (hX.mul ((hY.pow n).div_const _)).aestronglyMeasurable)
      (fun n => Filter.Eventually.of_forall fun η => ?_)
      (Filter.Eventually.of_forall fun η => (he η).summable) ?_
      (Filter.Eventually.of_forall fun η => (cexp_series _).mul_left _)
    · simp only [term,major,norm_mul,norm_div,norm_pow,Complex.norm_natCast,le_refl]
    · simp_rw [fun η => (he η).tsum_eq]
      exact (hX.norm.mul hY.norm.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp (n : ℕ) : 0 ≤ ∫ η, term n η ∂ρ := by
    simp only [term,← mul_div_assoc,integral_div]
    rw [div_eq_mul_inv,← Complex.ofReal_natCast,← Complex.ofReal_inv]
    exact mul_nonneg (hm n) (Complex.zero_le_real.mpr (by positivity))
  have h := (ht.summable.le_tsum 1 (fun n _ => hp n)).trans_eq ht.tsum_eq
  simpa only [term,pow_one,Nat.factorial_one,Nat.cast_one,div_one] using h

variable {N : ℕ+} {i j : Fin N} {h : i ≠ j} {T : Type} [Fintype T]
  {P : (T → Spin N) → ℂ}

theorem Series.exp_sub (hP : Series h P) :
    Series h (fun η => Complex.exp (P η) - P η) := by
  have hc := hP.cont.cexp.sub hP.cont
  refine ⟨hc,fun {G} hG => ⟨hc.mul hG.cont,?_⟩⟩
  intro X hx
  have hcont : Continuous (fun η => X η * G η) := hx.cont.mul hG.cont
  have hp (n : ℕ) : 0 ≤ ∫ η, X η * G η * P η ^ n ∂spinProduct N T := by
    simpa only [mul_assoc,mul_comm (G _)] using ((hP.pow n).act hG).test hx
  have hle := integral_le_cexp hcont hP.cont hp
  rw [← sub_nonneg,← integral_sub
    (f := fun η => X η * G η * Complex.exp (P η)) (g := fun η => X η * G η * P η)
    ((hcont.mul hP.cont.cexp).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hcont.mul hP.cont).integrable_of_hasCompactSupport (.of_compactSpace _))] at hle
  refine hle.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun η => ?_))
  ring

theorem Series.exp (hP : Series h P) : Series h (fun η => Complex.exp (P η)) :=
  (hP.exp_sub.add hP).congr (fun _ => sub_add_cancel _ _)

theorem Series.prod_le_exp_sum {I : Type} [Fintype I] (f : I → (T → Spin N) → ℂ)
    (hf : ∀ x, Series h (f x)) {G : (T → Spin N) → ℂ} (hG : Weight h G) :
    (∫ η, (∏ x, f x η) * G η ∂spinProduct N T) ≤
      ∫ η, Complex.exp (∑ x, f x η) * G η ∂spinProduct N T := by
  have hp := Series.prod Finset.univ f (fun x _ => hf x)
  have hq := (Series.sum Finset.univ f (fun x _ => hf x)).exp
  have hdiff := Series.prod_sub Finset.univ f (fun x η => Complex.exp (f x η))
    hf (fun x => (hf x).exp) (fun x => (hf x).exp_sub)
  have hle := (hdiff.act hG).integral_nonneg
  simp only [sub_mul,← Complex.exp_sum] at hle
  have hi : Integrable (fun η => (∏ x, f x η) * G η) (spinProduct N T) :=
    (hp.cont.mul hG.cont).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun η => Complex.exp (∑ x, f x η) * G η) (spinProduct N T) :=
    (hq.cont.mul hG.cont).integrable_of_hasCompactSupport (.of_compactSpace _)
  rwa [integral_sub hj hi,sub_nonneg] at hle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularCharge
end
