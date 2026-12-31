module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Axis

/-! Keep the possible failure of global direction selection in the
moment bound. Its coefficient is exponential only in the field cost
of the sampled sites, not in the volume of the torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open MeasureTheory PhaseDiagram Stiffness.Mark
open Real (exp)
open Direction (north)
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} {m δ W β h t : ℝ}

def projected (v : Spin N) (m : ℝ) := m * ⟪v.val,(north N).val⟫_ℝ

theorem projected_mem {v : Spin N} (hm : m ∈ Set.Icc (0:ℝ) 1)
    (hv : (1:ℝ)/2 ≤ ⟪v.val,(north N).val⟫_ℝ) :
    projected v m ∈ Set.Icc (0:ℝ) 1 ∧ m/2 ≤ projected v m := by
  have h₁ : ⟪v.val,(north N).val⟫_ℝ ≤ 1 :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans_eq (by simp))
  have h₂ : m/2 ≤ projected v m := by
    rw [projected,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hv hm.1
  exact ⟨⟨(div_nonneg hm.1 zero_le_two).trans h₂,(mul_le_of_le_one_right hm.1 h₁).trans hm.2⟩,h₂⟩

theorem amplitude_mem (v : Spin N) (σ : T → Spin N) (i : T) :
    amplitude v σ i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨abs_nonneg _,(abs_real_inner_le_norm _ _).trans_eq (by simp)⟩

private theorem score_upper (v : Spin N) (S : Finset T) (σ : T → Spin N)
    (hm : m ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    score S m t (along v.val (vectors σ)) ≤ exp (2 * |t| * S.card) := by
  have hu := (Finset.abs_sum_le_sum_abs (fun i => along v.val (vectors σ) i) S).trans
    (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => (amplitude_mem v σ i).2)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hu
  have hb := abs_sub _ ((S.card:ℝ) * m) |>.trans (add_le_add hu
    (show |(S.card:ℝ) * m| ≤ S.card by
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hm.1)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hm.2))
  apply Real.exp_le_exp.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hb (abs_nonneg t)).trans_eq (by ring)

variable [Fintype T]

def loss (μ : Measure (T → Spin N)) (m δ : ℝ) :=
  μ.real {σ | δ ≤ ‖torusMean σ - m • (north N).val‖}

private theorem score_good (v : Spin N) (S : Finset T) (σ : T → Spin N) (t : ℝ)
    (hσ : ‖torusMean σ - m • (north N).val‖ ≤ δ) :
    score S (projected v m) t (along v.val (vectors σ)) ≤
      exp (|t| * S.card * δ) *
        score S ⟪v.val,torusMean σ⟫_ℝ t (along v.val (vectors σ)) := by
  have hd : |⟪v.val,torusMean σ⟫_ℝ - projected v m| ≤ δ := by
    rw [projected, ← real_inner_smul_right, ← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (by simpa using hσ)
  have he : t * S.card * (⟪v.val,torusMean σ⟫_ℝ - projected v m) ≤ |t| * S.card * δ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  rw [score, score, ← Real.exp_add, Real.exp_le_exp]
  linarith only [he]

variable {μ : Measure (T → Spin N)} [IsFiniteMeasure μ] {v : Spin N} {S : Finset T}

/-- The centered Gaussian estimate and a single exceptional event. -/
theorem score_estimate (hm : projected v m ∈ Set.Icc (0:ℝ) 1)
    (hG : (∫ σ, score S ⟪v.val,torusMean σ⟫_ℝ t (along v.val (vectors σ)) ∂μ) ≤ exp W)
    (δ : ℝ) :
    (∫ σ, score S (projected v m) t (along v.val (vectors σ)) ∂μ) ≤
      exp (|t| * S.card * δ + W) + exp (2 * |t| * S.card) * loss μ m δ := by
  let E : Set (T → Spin N) := {σ | δ ≤ ‖torusMean σ - m • (north N).val‖}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (((continuous_torusMean N T).sub continuous_const).norm.measurable)
  let F (σ : T → Spin N) := score S ⟪v.val,torusMean σ⟫_ℝ t (along v.val (vectors σ))
  have hF : Continuous F := by
    have hX := (continuous_along v.val).comp (continuous_vectors (V := T))
    exact (continuous_const.mul ((continuous_finsetSum S fun i _ =>
      (continuous_apply i).comp hX).sub (continuous_const.mul
        (continuous_const.inner (𝕜 := ℝ) (continuous_torusMean N T))))).rexp
  have hi := (hF.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)).const_mul
    (exp (|t| * S.card * δ))
  have hj := ((integrable_const (μ := μ) (1:ℝ)).indicator hE).const_mul
    (exp (2 * |t| * S.card))
  have hc := (continuous_score S (projected v m) t).comp
    ((continuous_along v.val).comp (continuous_vectors (V := T)))
  refine le_trans (integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hi.add hj) ?_) ?_
  · intro σ
    rw [Pi.add_apply]
    by_cases hσ : σ ∈ E
    · rw [Set.indicator_of_mem hσ,mul_one]
      exact le_add_of_nonneg_of_le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (score_upper v S σ hm t)
    · rw [Set.indicator_of_notMem hσ,mul_zero,add_zero]
      exact score_good v S σ t (le_of_not_ge hσ)
  · simp only [Pi.add_apply]
    rw [integral_add hi hj, integral_const_mul, integral_const_mul,
      integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one, Real.exp_add]
    exact add_le_add (mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le) le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
