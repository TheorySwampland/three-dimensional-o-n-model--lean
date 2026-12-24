module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeTerm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Nonnegative expansions of the twisted partition function in circular
monomials, continuity/density-energy.md, lines 90–105. Every additional edge
without a rotation increases the integral, so sections can be cut from a
periodic cross-section -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical (AngularCharge.Term)
open QuantumFieldTheory.SpinField.Critical.AngularCharge
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open scoped ComplexOrder ComplexConjugate InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {T : Type} {F G K : (T → Spin N) → ℂ}


/-- Finite combinations of circular monomials with nonnegative coefficients. -/
def Combination (h : i ≠ j) (G : (T → Spin N) → ℂ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℝ) (X : Fin n → (T → Spin N) → ℂ),
    (∀ k, 0 ≤ c k) ∧ (∀ k, Term h (X k)) ∧ ∀ η, G η = ∑ k, (c k : ℂ) * X k η

variable {h : i ≠ j}

theorem Combination.term (hF : Term h F) {c : ℝ} (hc : 0 ≤ c) :
    Combination h (fun η => (c : ℂ) * F η) :=
  ⟨1, fun _ => c, fun _ => F, fun _ => hc, fun _ => hF, fun η => by simp⟩

theorem Combination.zero (h : i ≠ j) : Combination h (fun _ : T → Spin N => 0) :=
  ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, fun η => by simp⟩

theorem Combination.add (hF : Combination h F) (hG : Combination h G) :
    Combination h (fun η => F η + G η) := by
  obtain ⟨m, c, X, hc, hX, hF⟩ := hF
  obtain ⟨n, d, Y, hd, hY, hG⟩ := hG
  refine ⟨m + n, Fin.append c d, Fin.append X Y, ?_, ?_, fun η => ?_⟩
  · intro k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [Fin.append_left] using hc k
    · simpa only [Fin.append_right] using hd k
  · intro k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [Fin.append_left] using hX k
    · simpa only [Fin.append_right] using hY k
  · dsimp only
    rw [hF, hG, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

theorem Combination.sum {E : Type*} (s : Finset E) {G : E → (T → Spin N) → ℂ}
    (hG : ∀ e ∈ s, Combination h (G e)) : Combination h (fun η => ∑ e ∈ s, G e η) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Combination.zero h
  | insert e s he ih =>
    simp only [Finset.sum_insert he]
    exact (hG e (Finset.mem_insert_self _ _)).add
      (ih fun k hk => hG k (Finset.mem_insert_of_mem hk))

theorem Combination.continuous (hG : Combination h G) : Continuous G := by
  obtain ⟨n, c, X, _, hX, hG⟩ := hG
  rw [funext hG]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (hX k).cont

variable [Fintype T]

/-- Continuous functions whose integral against every monomial is nonnegative. -/
structure Positive (h : i ≠ j) (F : (T → Spin N) → ℂ) : Prop where
  cont : Continuous F
  nonneg : ∀ X, Term h X → 0 ≤ ∫ η, X η * F η ∂prior T N

theorem Positive.one (h : i ≠ j) : Positive h (fun _ : T → Spin N => 1) :=
  ⟨continuous_const, fun X hX => by simpa only [mul_one] using hX.integral_nonneg⟩

private theorem integrable {F : (T → Spin N) → ℂ} (hF : Continuous F) :
    Integrable F (prior T N) :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Linearity for continuous functions, in applied form. -/
theorem integral_minus {F G : (T → Spin N) → ℂ} (hF : Continuous F) (hG : Continuous G)
    (K : (T → Spin N) → ℂ) (hK : ∀ η, K η = F η - G η) :
    ∫ η, K η ∂prior T N = (∫ η, F η ∂prior T N) - ∫ η, G η ∂prior T N := by
  rw [← integral_sub (integrable hF) (integrable hG)]
  exact integral_congr_ae (Eventually.of_forall hK)

theorem Positive.mul (hF : Positive h F) (hG : Combination h G) :
    Positive h (fun η => G η * F η) := by
  refine ⟨hG.continuous.mul hF.cont, fun X hX => ?_⟩
  obtain ⟨n, c, Y, hc, hY, hG⟩ := hG
  let Z (k : Fin n) (η : T → Spin N) := (c k : ℂ) * ((X η * Y k η) * F η)
  have he (η : T → Spin N) : X η * (G η * F η) = ∑ k, Z k η := by
    rw [hG, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by unfold Z; ring
  have hz (k : Fin n) : Continuous (Z k) :=
    continuous_const.mul ((hX.cont.mul (hY k).cont).mul hF.cont)
  simp_rw [he]
  rw [integral_finsetSum _ fun k _ => integrable (hz k)]
  refine Finset.sum_nonneg fun k _ => ?_
  change 0 ≤ ∫ η, (c k : ℂ) * ((X η * Y k η) * F η) ∂prior T N
  rw [integral_const_mul]
  exact mul_nonneg (Complex.zero_le_real.mpr (hc k)) (hF.nonneg _ (hX.mul (hY k)))

theorem Positive.pow (hF : Positive h F) (hG : Combination h G) (k : ℕ) :
    Positive h (fun η => G η ^ k * F η) := by
  induction k with
  | zero => simpa only [pow_zero, one_mul] using hF
  | succ k ih => simpa only [pow_succ', mul_assoc] using ih.mul hG

theorem hasSum_integral (hF : Continuous F) (hG : Continuous G) :
    HasSum (fun k : ℕ => ∫ η, F η * (G η ^ k / (k.factorial : ℂ)) ∂prior T N)
      (∫ η, F η * Complex.exp (G η) ∂prior T N) := by
  refine hasSum_integral_of_dominated_convergence
    (fun k η => ‖F η‖ * (‖G η‖ ^ k / (k.factorial : ℝ)))
    (fun k => (hF.mul ((hG.pow k).div_const _)).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun η => by
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, le_refl])
    (Eventually.of_forall fun η =>
      ((QuantumFieldTheory.SpinField.Critical.exp_series ‖G η‖).mul_left ‖F η‖).summable) ?_
    (Eventually.of_forall fun η => ?_)
  · have he (η : T → Spin N) := ((QuantumFieldTheory.SpinField.Critical.exp_series
      ‖G η‖).mul_left ‖F η‖).tsum_eq
    simp_rw [he]
    exact (hF.norm.mul hG.norm.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)
  · refine HasSum.mul_left _ ?_
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (G η)

/-- Multiplication by the exponential of a combination increases every
integral against a monomial. -/
theorem Positive.exp_sub (hF : Positive h F) (hG : Combination h G) :
    Positive h (fun η => Complex.exp (G η) * F η - F η) := by
  refine ⟨(hG.continuous.cexp.mul hF.cont).sub hF.cont, fun X hX => ?_⟩
  have hs := hasSum_integral (hX.cont.mul hF.cont) hG.continuous
  have hk (k : ℕ) : 0 ≤ ∫ η, X η * F η * (G η ^ k / (k.factorial : ℂ)) ∂prior T N := by
    have he : (fun η => X η * F η * (G η ^ k / (k.factorial : ℂ))) =
        fun η => (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (X η * (G η ^ k * F η)) := by
      funext η
      push_cast
      ring
    rw [he, integral_const_mul]
    exact mul_nonneg (Complex.zero_le_real.mpr (by positivity)) ((hF.pow hG k).nonneg X hX)
  have h0 := hs.summable.le_tsum 0 fun k _ => hk k
  rw [hs.tsum_eq] at h0
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at h0
  rw [integral_minus ((hX.cont.mul hF.cont).mul hG.continuous.cexp) (hX.cont.mul hF.cont) _
    fun η => by simp only [Pi.mul_apply]; ring]
  exact sub_nonneg.mpr h0

theorem Positive.exp (hF : Positive h F) (hG : Combination h G) :
    Positive h (fun η => Complex.exp (G η) * F η) := by
  refine ⟨hG.continuous.cexp.mul hF.cont, fun X hX => ?_⟩
  have h0 := (hF.exp_sub hG).nonneg X hX
  rw [integral_minus (hX.cont.mul (hG.continuous.cexp.mul hF.cont)) (hX.cont.mul hF.cont) _
    fun η => by simp only [Pi.mul_apply]; ring] at h0
  exact (hF.nonneg X hX).trans (sub_nonneg.mp h0)

theorem integral_exp_nonneg (hF : Combination h F) :
    0 ≤ ∫ η, Complex.exp (F η) ∂prior T N := by
  simpa only [mul_one, one_mul] using
    ((Positive.one (T := T) h).exp hF).nonneg _ (Term.one h)

theorem integral_exp_mono (hF : Combination h F) (hG : Combination h G) :
    ∫ η, Complex.exp (F η) ∂prior T N ≤ ∫ η, Complex.exp (F η + G η) ∂prior T N := by
  have hp := (Positive.one (T := T) h).exp hF
  have h0 := (hp.exp_sub hG).nonneg _ (Term.one h)
  rw [integral_minus (F := fun η => Complex.exp (F η + G η)) (G := fun η => Complex.exp (F η))
    (hF.continuous.add hG.continuous).cexp hF.continuous.cexp _
    fun η => by rw [Complex.exp_add]; ring] at h0
  exact sub_nonneg.mp h0

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
