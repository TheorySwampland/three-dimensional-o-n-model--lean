module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Average
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Chart
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The finite Gibbs measure in the coordinates of two orthogonal axes. Given
the orthogonal components and the angles, the signs on the two axes are
independent Ising signs, and the angles have the product of the two partition
functions as density, continuity/scalar-variance/transport.md, section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function MeasureTheory
open LeeYang (prior mean partition)
open FixedCenter.Large.Wick (signed energy)
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {H : V → SpinSpace N}

namespace Axes

variable (E : Axes N)

include E in
theorem two_le : 2 ≤ N.val := by
  have h : Orthonormal ℝ ![E.p, E.q] := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      exacts [E.norm_p, E.norm_q]
    · fin_cases i <;> fin_cases j
      exacts [(hij rfl).elim, E.orthogonal, E.inner_qp, (hij rfl).elim]
  simpa using h.linearIndependent.fintype_card_le_finrank

/-- The weight of the components orthogonal to both axes. -/
def outer (J : V → V → ℝ) (H : V → SpinSpace N) (u : V → Spin N) : ℝ :=
  Real.exp (action J H fun i => E.base (u i).val)

omit [DecidableEq V] in
theorem outer_pos (u : V → Spin N) : 0 < E.outer J H u := Real.exp_pos _

omit [DecidableEq V] in
theorem continuous_outer : Continuous (E.outer J H) :=
  (continuous_action.comp (continuous_pi fun i =>
    E.continuous_base.comp (continuous_subtypeVal.comp (continuous_apply i)))).rexp

omit [Fintype V] [DecidableEq V] in
theorem drop_drop (x : V → SpinSpace N) : drop E.q (drop E.p x) = fun i => E.base (x i) := by
  funext i
  simp only [drop, base, inner_sub_right, real_inner_smul_right, E.inner_qp, mul_zero, sub_zero]

omit [Fintype V] [DecidableEq V] in
theorem along_drop (x : V → SpinSpace N) : along E.q (drop E.p x) = along E.q x := by
  funext i
  simp only [along, drop, inner_sub_right, real_inner_smul_right, E.inner_qp, mul_zero, sub_zero]

omit [DecidableEq V] in
/-- The exponent splits into two Ising exponents and the orthogonal part. -/
theorem action_sample (u : V → Spin N) (t : V → ℝ) (s z : V → ℤˣ) :
    spinAction J H (E.sample u t s z) =
      (energy J (signed s (first (E.radii u) t)) +
        ∑ i, along E.p H i * signed s (first (E.radii u) t) i) +
      (energy J (signed z (second (E.radii u) t)) +
        ∑ i, along E.q H i * signed z (second (E.radii u) t) i) +
      action J H fun i => E.base (u i).val := by
  rw [spinAction, action_split E.norm_p, action_split E.norm_q (drop E.p _), along_drop, drop_drop,
    along_p_sample, along_q_sample]
  have h : (fun i => E.base (vectors (E.sample u t s z) i)) = fun i => E.base (u i).val :=
    funext fun i => E.base_sample u t s z i
  rw [h]
  ring

/-- Independent signs on the two axes at fixed components and angles. -/
theorem signAverage_mul (u : V → Spin N) (t : V → ℝ) (f g : (V → ℤˣ) → ℝ) :
    signAverage (fun s z => f s * g z * Real.exp (spinAction J H (E.sample u t s z))) =
      E.outer J H u * (signSum J (along E.p H) f (first (E.radii u) t) *
        signSum J (along E.q H) g (second (E.radii u) t)) := by
  simp only [signAverage, signSum, action_sample, Real.exp_add _ (action J H _), outer]
  rw [div_mul_div_comm, Finset.sum_mul_sum, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Real.exp_add (energy J _ + _) (energy J _ + _)]
  ring

theorem signAverage_congr {F G : (V → ℤˣ) → (V → ℤˣ) → ℝ}
    (h : ∀ s z, F s z = G s z) : signAverage F = signAverage G := by
  simp only [signAverage, h]

theorem signAverage_add (F G : (V → ℤˣ) → (V → ℤˣ) → ℝ) :
    signAverage (fun s z => F s z + G s z) = signAverage F + signAverage G := by
  simp only [signAverage, Finset.sum_add_distrib, add_div]

theorem signAverage_const_mul (c : ℝ) (F : (V → ℤˣ) → (V → ℤˣ) → ℝ) :
    signAverage (fun s z => c * F s z) = c * signAverage F := by
  simp only [signAverage, ← Finset.mul_sum, mul_div_assoc]

/-- The Gibbs mean of a function of the orthogonal components, the angles and
the signs on both axes. -/
def chartMean (J : V → V → ℝ) (H : V → SpinSpace N)
    (F : (V → Spin N) → (V → ℝ) → (V → ℤˣ) → (V → ℤˣ) → ℝ) : ℝ :=
  (∫ u, ∫ t, signAverage (fun s z => F u t s z * Real.exp (spinAction J H (E.sample u t s z)))
    ∂angles V ∂prior V N) / partition (spinAction J H)

/-- The Gibbs measure in the coordinates of the two axes. -/
theorem chartMean_sample {G : (V → Spin N) → ℝ} (hG : Continuous G) :
    E.chartMean J H (fun u t s z => G (E.sample u t s z)) = mean (spinAction J H) G := by
  rw [chartMean, mean, E.integral_sample (G := fun σ => G σ * Real.exp (spinAction J H σ))
    (hG.mul continuous_spinAction.rexp)]

/-- The mean of a function of the components and the angles. -/
theorem chartMean_angle (F : (V → Spin N) → (V → ℝ) → ℝ) :
    E.chartMean J H (fun u t _ _ => F u t) =
      (∫ u, E.outer J H u * ∫ t, F u t *
        angleWeight J (along E.p H) (along E.q H) (E.radii u) t ∂angles V ∂prior V N) /
          partition (spinAction J H) := by
  rw [chartMean]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only
  have h := E.signAverage_mul (J := J) (H := H) u t (fun _ => 1) fun _ => 1
  simp only [one_mul] at h
  rw [signAverage_const_mul, h]
  change F u t * (E.outer J H u * angleWeight J _ _ _ _) = _
  ring

/-- Means agree if the angular integrals agree for all components. -/
theorem chartMean_congr {F G : (V → Spin N) → (V → ℝ) → (V → ℤˣ) → (V → ℤˣ) → ℝ}
    (h : ∀ u, ∫ t, signAverage (fun s z =>
        F u t s z * Real.exp (spinAction J H (E.sample u t s z))) ∂angles V =
      ∫ t, signAverage (fun s z =>
        G u t s z * Real.exp (spinAction J H (E.sample u t s z))) ∂angles V) :
    E.chartMean J H F = E.chartMean J H G := by
  simp only [chartMean, h]

omit [Fintype V] [DecidableEq V] in
theorem radii_le_one (u : V → Spin N) (i : V) : E.radii u i ≤ 1 := E.radius_le_one _

omit [Fintype V] [DecidableEq V] in
theorem radii_nonneg (u : V → Spin N) (i : V) : 0 ≤ E.radii u i := E.radius_nonneg _

end Axes

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
