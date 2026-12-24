module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! One stay read from its end. The environment before the stay, weighted with the
law of the environment, integrates to the mean sign of the second colour at the
end of the stay, continuity/road.md (12). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Set ProbabilityTheory
open Color
open Mark (Axes)
open Local (p_swirl q_swirl amplitude_swirlAt)
open Directional (adjacent)
open scoped ENNReal InnerProductSpace

variable {N : ℕ+} {β α θ : ℝ} {E : Axes N} {x y : Site} {B : Finset Site}
  {η : SpinConfiguration N}

/-- The total rate of the jumps into x. -/
def inflow (β : ℝ) (E : Axes N) (x : Site) (η : SpinConfiguration N) : ℝ :=
  height β 0 (amplitude E.p η) x * pressure β (amplitude E.q η) x

/-- A weight between a constant and one which grows along the path at rate α. -/
def clock (α : ℝ) (E : Axes N) (B : Finset Site) (η : SpinConfiguration N) : ℝ :=
  Real.exp (-(α * allowance E B η))

/-- The density of the environment before a stay of length θ which ends at η. -/
def former (β α : ℝ) (E : Axes N) (B : Finset Site) (x : Site) (θ : ℝ)
    (η : SpinConfiguration N) : ℝ≥0∞ :=
  ENNReal.ofReal (clock α E B (swirlAt E x (-θ) η)) *
    ENNReal.ofReal (α * speed β E x (swirlAt E x (-θ) η) + inflow β E x (swirlAt E x (-θ) η)) *
      density β E x θ (swirlAt E x (-θ) η) * ENNReal.ofReal (back β E x θ η)

theorem amplitude_p_backward (h : η ∈ covered E)
    (h0 : 0 ≤ amplitude E.p η x * Real.cos θ + amplitude E.q η x * Real.sin θ) :
    amplitude E.p (swirlAt E x (-θ) η) = Function.update (amplitude E.p η) x
      (amplitude E.p η x * Real.cos θ + amplitude E.q η x * Real.sin θ) := by
  have h1 := amplitude_p_forward (E := E) (x := x) (θ := -θ) h
  rw [Real.cos_neg, Real.sin_neg, mul_neg, sub_neg_eq_add] at h1
  exact h1 h0

theorem amplitude_q_backward (h : η ∈ covered E)
    (h0 : 0 ≤ amplitude E.q η x * Real.cos θ - amplitude E.p η x * Real.sin θ) :
    amplitude E.q (swirlAt E x (-θ) η) = Function.update (amplitude E.q η) x
      (amplitude E.q η x * Real.cos θ - amplitude E.p η x * Real.sin θ) := by
  have h1 := amplitude_q_forward (E := E) (x := x) (θ := -θ) h
  rw [Real.cos_neg, Real.sin_neg, mul_neg, neg_add_eq_sub] at h1
  exact h1 h0

theorem swirlAt_covered_backward (h : η ∈ covered E)
    (hp : 0 ≤ amplitude E.p η x * Real.cos θ + amplitude E.q η x * Real.sin θ)
    (hq : 0 ≤ amplitude E.q η x * Real.cos θ - amplitude E.p η x * Real.sin θ) :
    swirlAt E x (-θ) η ∈ covered E := by
  refine swirlAt_covered h ?_ ?_
  · rwa [Real.cos_neg, Real.sin_neg, mul_neg, sub_neg_eq_add]
  · rwa [Real.cos_neg, Real.sin_neg, mul_neg, neg_add_eq_sub]

/-- The first coordinate was larger before the stay. -/
theorem le_backward (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hb : η ∈ behind E x θ) :
    amplitude E.p η x ≤ amplitude E.p η x * Real.cos θ + amplitude E.q η x * Real.sin θ := by
  obtain ⟨hp, hq, hd⟩ := hb
  set a := amplitude E.p η x
  set b := amplitude E.q η x
  have hc := cos_pos_of_quarter hθ
  have hs := sin_nonneg_of_quarter hθ
  have hk := Real.cos_sq_add_sin_sq θ
  have hc1 := Real.cos_le_one θ
  refine le_of_mul_le_mul_right ?_ hc
  nlinarith [mul_nonneg hs hd.le, mul_nonneg hp.le (sub_nonneg.mpr hc1)]

private theorem cancel {c e m n p a b d u : ℝ} (hm : m ≠ 0) (h : a * b = 1) :
    c * e * (α * (m * n) + u * m * p) * (a / m) * (b * d) =
      α * (c * e) * (d * n) + c * e * (u * (d * p)) := by
  field_simp
  linear_combination (c * e * d * (α * n + u * p)) * h

/-- The value of the former density. -/
theorem former_eq (hβ : 0 ≤ β) (hα : 0 ≤ α) (h : η ∈ covered E) (hx : x ∈ B)
    (hl : Lively β E x η) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hb : η ∈ behind E x θ) :
    former β α E B x θ η = ENNReal.ofReal
      (α * (clock α E B η * Real.exp (-(α * θ))) * climb β (amplitude E.q η) x
          (amplitude E.q η x * Real.cos θ - amplitude E.p η x * Real.sin θ) +
        clock α E B η * Real.exp (-(α * θ)) *
          ((amplitude E.p η x * Real.cos θ + amplitude E.q η x * Real.sin θ) *
            (tilt β (amplitude E.q η) x
              (amplitude E.q η x * Real.cos θ - amplitude E.p η x * Real.sin θ) *
                pressure β (Function.update (amplitude E.q η) x
                  (amplitude E.q η x * Real.cos θ - amplitude E.p η x * Real.sin θ)) x))) := by
  have hle := le_backward hθ hb
  obtain ⟨hp, hq, hd⟩ := hb
  have hk := Real.cos_sq_add_sin_sq θ
  have hu : 0 < amplitude E.p η x * Real.cos θ + amplitude E.q η x * Real.sin θ := hp.trans_le hle
  have hA := amplitude_p_backward h hu.le
  have hB := amplitude_q_backward h hd.le
  have hcov := swirlAt_covered_backward h hu.le hd.le
  have hnA := amplitude_nonneg' E.p η
  have hnB := amplitude_nonneg' E.q η
  have hturn : (amplitude E.p η x * Real.cos θ + amplitude E.q η x * Real.sin θ) * Real.cos θ -
      (amplitude E.q η x * Real.cos θ - amplitude E.p η x * Real.sin θ) * Real.sin θ =
        amplitude E.p η x := by linear_combination amplitude E.p η x * hk
  have hah : swirlAt E x (-θ) η ∈ ahead E x θ := by
    rw [ahead, mem_ofPred_eq, hA, hB, Function.update_self, Function.update_self, hturn]
    exact ⟨hu, hd, hp⟩
  have hclock : clock α E B (swirlAt E x (-θ) η) = clock α E B η * Real.exp (-(α * θ)) := by
    have h1 := allowance_forward hx hcov hθ hah
    rw [swirlAt_neg'] at h1
    rw [clock, clock, h1, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have hM : 0 < magnet β 0 (Function.update (amplitude E.p η) x
      (amplitude E.p η x * Real.cos θ + amplitude E.q η x * Real.sin θ)) x := by
    refine hl.2.2.trans_le (magnet_mono hβ le_rfl le_rfl hnA (fun y => ?_) x)
    by_cases hy : y = x
    · subst hy
      rwa [Function.update_self]
    · rw [Function.update_of_ne hy]
  have hdens : density β E x θ (swirlAt E x (-θ) η) = ENNReal.ofReal
      (tilt β (Function.update (amplitude E.p η) x
        (amplitude E.p η x * Real.cos θ + amplitude E.q η x * Real.sin θ)) x (amplitude E.p η x) /
          magnet β 0 (Function.update (amplitude E.p η) x
            (amplitude E.p η x * Real.cos θ + amplitude E.q η x * Real.sin θ)) x) := by
    rw [density, indicator_of_mem hah, hA, hB, Function.update_self, Function.update_self, hturn]
  have ht := tilt_update hβ hnA x hu.le (amplitude E.p η x)
  rw [tilt_self] at ht
  have hnB' := update_nonneg (x := x) hnB hd.le
  have hv : 0 ≤ α * speed β E x (swirlAt E x (-θ) η) + inflow β E x (swirlAt E x (-θ) η) := by
    refine add_nonneg (mul_nonneg hα (mul_nonneg ?_ ?_)) (mul_nonneg ?_ ?_)
    · exact magnet_nonneg hβ le_rfl (amplitude_nonneg' _ _) x
    · exact magnet_nonneg hβ le_rfl (amplitude_nonneg' _ _) x
    · exact height_nonneg hβ le_rfl (amplitude_nonneg' _ _) x
    · exact pressure_nonneg hβ (amplitude_nonneg' _ _) x
  have hc : 0 ≤ clock α E B (swirlAt E x (-θ) η) := (Real.exp_pos _).le
  rw [former, hdens, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (mul_nonneg hc hv),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc hv)
      (div_nonneg (tilt_pos _ _ _ _).le hM.le))]
  refine congrArg ENNReal.ofReal ?_
  rw [hclock, speed, inflow, back, hA, hB, height, Function.update_self,
    climb_eq hβ hnB x hd.le]
  exact cancel hM.ne' ht

/-- The former density integrates to the mean sign of the second colour. -/
theorem lintegral_former (hβ : 0 ≤ β) (hα : 0 ≤ α) (h : η ∈ covered E) (hx : x ∈ B)
    (hl : Lively β E x η) : ∫⁻ θ in Ioo 0 (Real.pi / 2),
      (behind E x θ).indicator (fun η => former β α E B x θ η) η =
        ENNReal.ofReal (clock α E B η * magnet β 0 (amplitude E.q η) x) := by
  have hnB := amplitude_nonneg' E.q η
  have hs := lintegral_sweep (f := climb β (amplitude E.q η) x)
    (f' := fun t => tilt β (amplitude E.q η) x t *
      pressure β (Function.update (amplitude E.q η) x t) x)
    (w := fun θ => clock α E B η * Real.exp (-(α * θ)))
    (w' := fun θ => -(α * (clock α E B η * Real.exp (-(α * θ))))) hl.1 hl.2.1
    (fun t ht => hasDerivAt_climb hβ hnB x ht) (climb_zero hβ hnB x)
    (fun t ht => by
      rw [climb_eq hβ hnB x ht]
      exact mul_nonneg (tilt_pos _ _ _ _).le (magnet_nonneg hβ le_rfl (update_nonneg hnB ht) x))
    (fun t ht => mul_nonneg (tilt_pos _ _ _ _).le (pressure_nonneg hβ (update_nonneg hnB ht) x))
    (fun θ => by
      have h1 := (((hasDerivAt_id' θ).const_mul (-α)).exp).const_mul (clock α E B η)
      simp only [neg_mul, mul_one] at h1
      refine h1.congr_deriv ?_
      ring)
    (fun θ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (fun θ _ => neg_nonpos.mpr (mul_nonneg hα (mul_nonneg (Real.exp_pos _).le
      (Real.exp_pos _).le)))
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one, climb_self] at hs
  rw [← hs]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  by_cases hd : 0 < amplitude E.q η x * Real.cos θ - amplitude E.p η x * Real.sin θ
  · have hb : η ∈ behind E x θ := ⟨hl.1, hl.2.1, hd⟩
    rw [indicator_of_mem hb, former_eq hβ hα h hx hl hθ hb, ite_eq_left hd, neg_neg]
  · rw [indicator_of_notMem fun hb : η ∈ behind E x θ => hd hb.2.2, ite_eq_right hd]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
