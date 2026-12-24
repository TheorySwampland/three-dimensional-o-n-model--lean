module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Instance
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Fejer
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Scale

/-! The twist kernel of every homogeneous phase has a bounded symbol that is
continuous off zero momentum and has one modulus of continuity at every small
scale. The contact term adds a point mass at the origin and only changes the
constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open MeasureTheory PhaseDiagram

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T S : SpinSpace N →L[ℝ] SpinSpace N}

namespace Twist

/-- A point mass at the origin preserves the decay estimates. -/
theorem IsTame.point_sub {K : Site → ℝ} {C : ℝ} (h : IsTame K C) (c : ℝ) :
    IsTame (fun x => (if x = 0 then c else 0) - K x) (C + 82 * |c|) := by
  have hc := abs_nonneg c
  constructor
  · intro x
    have h1 : |(if x = 0 then c else 0)| * weight x ^ 3 ≤ |c| := by
      split_ifs with hx
      · subst hx
        simp [weight]
      · simp
    have h2 := mul_le_mul_of_nonneg_right (abs_sub (if x = 0 then c else 0) (K x))
      (pow_nonneg (weight_pos x).le 3)
    linarith only [h1, h2, h.decay x, hc]
  · intro v x
    have h1 : |(if x + vec v = 0 then c else 0) - (if x = 0 then c else 0)| *
        (1 + |(level v x : ℝ)|)^4 ≤ 82 * |c| := by
      by_cases hx : x = 0
      · subst hx
        have hv : vec v ≠ 0 := fun h0 => by
          have := level_vec v
          rw [h0] at this
          simp [level] at this
        simp only [zero_add, hv, ite_false, ite_true, zero_sub, abs_neg, level, Pi.zero_apply]
        norm_num
        linarith only [hc]
      · by_cases hy : x + vec v = 0
        · have hl : level v x = -2 := by
            have := congrArg (level v) hy
            rw [level_add, level_vec] at this
            simp only [level, Pi.zero_apply] at this ⊢
            omega
          simp only [hx, hy, ite_false, ite_true, sub_zero, hl]
          norm_num
          linarith only [hc]
        · simp only [hx, hy, ite_false, sub_self, abs_zero, zero_mul]
          positivity
    have h2 := h.step v x
    have h3 : |(if x + vec v = 0 then c else 0) - K (x + vec v) - ((if x = 0 then c else 0) - K x)| ≤
        |(if x + vec v = 0 then c else 0) - (if x = 0 then c else 0)| + |K (x + vec v) - K x| := by
      refine (le_of_eq (congrArg abs ?_)).trans (abs_sub _ _)
      ring
    have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (show 0 ≤ 1 + |(level v x : ℝ)| by positivity) 4)
    linarith only [h1, h2, h4]

/-- The pair of generators as a family over the labels. -/
def both (T S : SpinSpace N →L[ℝ] SpinSpace N) (b : Bool) : SpinSpace N →L[ℝ] SpinSpace N :=
  if b then S else T

/-- The contact coefficient of the twist kernel. -/
def contactAt (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T S : SpinSpace N →L[ℝ] SpinSpace N) (i j : Fin 3) : ℝ :=
  if i = j then (Ward.contact β ν T S i + Ward.contact β ν S T i) / 2 else 0

theorem twist_eq_point (i j : Fin 3) : twist β ν T S i j = fun x =>
    (if x = 0 then contactAt β ν T S i j else 0) -
      corr β ν (both T S) (false,(i,true)) (true,(j,true)) x := by
  funext x
  rw [Ward.twist_eq]
  refine congrArg₂ (· - ·) ?_ rfl
  unfold contactAt
  split_ifs <;> simp_all

/-- The decay constant and the bound of the averages depend only on the state and generators. -/
theorem twist_estimates (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) (hS : S.adjoint = -S)
    (i j : Fin 3) : ∃ C B : ℝ, IsTame (twist β ν T S i j) C ∧
      ∀ n k, ‖transform (twist β ν T S i j) (fejer n) k‖ ≤ B := by
  have hp := isPositive_corr (M := ‖T‖^2 + ‖S‖^2) hβ hν (A := both T S)
    (fun b => by cases b <;> simp [both, hT, hS])
    (fun b => by
      cases b
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _))
  let A := β * (‖T‖^2 + ‖S‖^2)
  let c := contactAt β ν T S i j
  let K := corr β ν (both T S) (false,(i,true)) (true,(j,true))
  refine ⟨131072 * IsPositive.decayConst * A + 82 * |c|, |c| + 4 * A, ?_, fun n k => ?_⟩
  · rw [twist_eq_point]
    exact (hp.isTame _ _).point_sub c
  · have hb := norm_transform_fejer_le (fun S f g => hp.form (false,(i,true)) (true,(j,true)) S S f g) n k
    have he : transform (twist β ν T S i j) (fejer n) k = (fejer n 0 * c : ℝ) - transform K (fejer n) k := by
      rw [twist_eq_point, transform_fejer, transform_fejer]
      have h0 : (0 : Site) ∈ cube (n+1) := mem_cube.mpr (by rw [norm_zero]; positivity)
      have h1 : ∑ x ∈ cube (n+1), ((fejer n x * (if x = 0 then c else 0) : ℝ) : ℂ) * wave k x =
          (fejer n 0 * c : ℝ) := by
        rw [Finset.sum_eq_single_of_mem 0 h0 fun x _ hx => by simp [hx]]
        simp
      rw [← h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast
      ring
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hb)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejer_nonneg n 0)]
    exact mul_le_of_le_one_left (abs_nonneg _) (fejer_le_one n 0)

end Twist

/-- The regular symbol of the twist kernel in the midpoint convention. -/
def twistSymbol (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T S : SpinSpace N →L[ℝ] SpinSpace N) (i j : Fin 3) (k : Momentum) : ℂ :=
  Twist.symbol (twist β ν T S i j) (midpoint i j) k

theorem hasSymbol_twistSymbol (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hS : S.adjoint = -S) (i j : Fin 3) :
    HasSymbol (twist β ν T S i j) (midpoint i j) (twistSymbol β ν T S i j) ∧
      IsScaleRegular 0 (twistSymbol β ν T S i j) := by
  obtain ⟨C,B,h,hB⟩ := Twist.twist_estimates hβ hν hT hS i j
  exact ⟨Twist.hasSymbol h hB _, Twist.isScaleRegular h hB _⟩

/-- Every twist kernel of a homogeneous phase has a bounded scale-regular symbol. -/
theorem hasTwistSymbols {N : ℕ+} (_hN : 2 ≤ N.val) {β : ℝ} (hβ : 0 < β)
    {ν : ProbabilityMeasure (SpinConfiguration N)} (hν : IsPhase β ν) : HasTwistSymbols β ν :=
  fun T S hT hS i j => ⟨twistSymbol β ν T S i j, hasSymbol_twistSymbol hβ hν hT hS i j⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
