module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Score
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith

/-! Quadrant derivatives of conditional expectations, and the second derivatives
of the logarithm of the density of the angles, continuity/scalar-variance/field.md
(5) and (7). The first derivative of the logarithm of the density at `x` is the
mean score `drift`, and its derivative in the angle at `y` is `curvature`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open MeasureTheory
open Mark (Axes)
open Color (amplitude swirl swirlAt)
open QFTModel.ONModel3D.StatisticalMechanics.Directional (adjacent)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β s : ℝ} {E : Axes N} {v : Option (Finset Site)} {η : SpinConfiguration N}
  {A : Finset Site} {x y : Site}

/-- The change of the amplitudes at the turned site. -/
theorem hasDerivAt_p_swirl (E : Axes N) (w : Spin N) (hp : 0 < ⟪E.p, w.val⟫_ℝ) :
    HasDerivAt (fun θ => |⟪E.p, (swirl E θ w).val⟫_ℝ|) (-⟪E.q, w.val⟫_ℝ) 0 := by
  have h1 : HasDerivAt (fun θ => ⟪E.p, (swirl E θ w).val⟫_ℝ) (-⟪E.q, w.val⟫_ℝ) 0 := by
    simp only [p_swirl]
    refine (((Real.hasDerivAt_cos 0).const_mul _).fun_sub
      ((Real.hasDerivAt_sin 0).const_mul _)).congr_deriv ?_
    simp
  have h0 : ⟪E.p, (swirl E 0 w).val⟫_ℝ = ⟪E.p, w.val⟫_ℝ := by simp [p_swirl]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [h1.continuousAt.eventually_const_lt (h0 ▸ hp)] with θ hθ
  exact abs_of_pos hθ

theorem hasDerivAt_q_swirl (E : Axes N) (w : Spin N) (hq : 0 < ⟪E.q, w.val⟫_ℝ) :
    HasDerivAt (fun θ => |⟪E.q, (swirl E θ w).val⟫_ℝ|) ⟪E.p, w.val⟫_ℝ 0 := by
  have h1 : HasDerivAt (fun θ => ⟪E.q, (swirl E θ w).val⟫_ℝ) ⟪E.p, w.val⟫_ℝ 0 := by
    simp only [q_swirl]
    refine (((Real.hasDerivAt_sin 0).const_mul _).fun_add
      ((Real.hasDerivAt_cos 0).const_mul _)).congr_deriv ?_
    simp
  have h0 : ⟪E.q, (swirl E 0 w).val⟫_ℝ = ⟪E.q, w.val⟫_ℝ := by simp [q_swirl]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [h1.continuousAt.eventually_const_lt (h0 ▸ hq)] with θ hθ
  exact abs_of_pos hθ

/-- The quadrant derivative of a conditional expectation. -/
theorem hasDerivAt_pair (hβ : 0 ≤ β) (v : Option (Finset Site)) (hp : 0 < ⟪E.p, (η x).val⟫_ℝ)
    (hq : 0 < ⟪E.q, (η x).val⟫_ℝ) {F : ℝ → Tables → ℝ} {F' : Tables → ℝ}
    (hF : ∀ t, Reads A (F t)) (hd : ∀ p, HasDerivAt (fun t => F t p) (F' p) 0) :
    HasDerivAt (fun θ => ∫ p, F θ p ∂pairLaw β s E v (swirlAt E x θ η))
      (∫ p, F' p ∂pairLaw β s E v η +
        (∫ p, F 0 p * score β s E v x η p ∂pairLaw β s E v η -
          (∫ p, F 0 p ∂pairLaw β s E v η) * ∫ p, score β s E v x η p ∂pairLaw β s E v η)) 0 := by
  let R := pairLaw β s E v η
  let Δ (θ : ℝ) (p : Tables) := (|⟪E.p, (swirl E θ (η x)).val⟫_ℝ| - amplitude E.p η x) *
        tension β s v (amplitude E.p η) x p.1 +
      (|⟪E.q, (swirl E θ (η x)).val⟫_ℝ| - amplitude E.q η x) *
        tension β s v (amplitude E.q η) x p.2
  have ha : amplitude E.p η x = ⟪E.p, (η x).val⟫_ℝ := abs_of_pos hp
  have hb : amplitude E.q η x = ⟪E.q, (η x).val⟫_ℝ := abs_of_pos hq
  have hΔ0 (p : Tables) : Δ 0 p = 0 := by
    simp only [Δ, p_swirl, q_swirl, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero,
      zero_add, amplitude, sub_self, zero_mul]
  have hΔ (p : Tables) : HasDerivAt (fun θ => Δ θ p) (score β s E v x η p) 0 := by
    have h1 := (((hasDerivAt_p_swirl E (η x) hp).sub_const (amplitude E.p η x)).mul_const
      (tension β s v (amplitude E.p η) x p.1)).fun_add
        (((hasDerivAt_q_swirl E (η x) hq).sub_const (amplitude E.q η x)).mul_const
          (tension β s v (amplitude E.q η) x p.2))
    refine h1.congr_deriv ?_
    rw [score, ha, hb]
    ring
  have hexp (p : Tables) : HasDerivAt (fun θ => Real.exp (Δ θ p)) (score β s E v x η p) 0 := by
    refine (hΔ p).exp.congr_deriv ?_
    rw [hΔ0, Real.exp_zero, one_mul]
  have hread (θ : ℝ) : Reads (star x) fun p => Real.exp (Δ θ p) := by
    have h1 (a : Site → ℝ) (c : ℝ) : Reads (star x) fun p : Tables =>
        c * tension β s v a x p.1 := fun p q h => by
      have hx := h x (Finset.mem_insert_self _ _)
      simp only [tension]
      rw [hx.1, Finset.sum_congr rfl fun y hy => by rw [(h y (Finset.mem_insert_of_mem hy)).1]]
    have h2 (a : Site → ℝ) (c : ℝ) : Reads (star x) fun p : Tables =>
        c * tension β s v a x p.2 := fun p q h => by
      have hx := h x (Finset.mem_insert_self _ _)
      simp only [tension]
      rw [hx.2, Finset.sum_congr rfl fun y hy => by rw [(h y (Finset.mem_insert_of_mem hy)).2]]
    exact ((h1 _ _).map₂ (h2 _ _) (· + ·)).comp Real.exp
  have hN := hasDerivAt_integral R (A := A ∪ star x)
    (F := fun θ p => F θ p * Real.exp (Δ θ p))
    (F' := fun p => F' p + F 0 p * score β s E v x η p) (θ := 0)
    (fun θ => ((hF θ).mono Finset.subset_union_left).map₂
      ((hread θ).mono Finset.subset_union_right) (· * ·)) fun p => by
        refine ((hd p).fun_mul (hexp p)).congr_deriv ?_
        rw [hΔ0, Real.exp_zero, mul_one]
  have hZ := hasDerivAt_integral R (F := fun θ p => Real.exp (Δ θ p)) hread hexp
  have hZ0 : ∫ p, Real.exp (Δ 0 p) ∂R = 1 := by
    simp only [hΔ0, Real.exp_zero, integral_const, probReal_univ, one_smul]
  have hN0 : ∫ p, F 0 p * Real.exp (Δ 0 p) ∂R = ∫ p, F 0 p ∂R := by
    simp only [hΔ0, Real.exp_zero, mul_one]
  have hF' : Reads A F' := fun p q h => by
    have h1 : (fun t => F t p) = fun t => F t q := funext fun t => hF t p q h
    have h2 := hd p
    rw [h1] at h2
    exact h2.unique (hd q)
  have hFs : Reads (A ∪ star x) fun p => F 0 p * score β s E v x η p :=
    ((hF 0).mono Finset.subset_union_left).map₂
      ((reads_score β s E v x η).mono Finset.subset_union_right) (· * ·)
  have hq' := hN.fun_div hZ (by rw [hZ0]; exact one_ne_zero)
  have he : (fun θ => ∫ p, F θ p ∂pairLaw β s E v (swirlAt E x θ η)) = fun θ =>
      (∫ p, F θ p * Real.exp (Δ θ p) ∂R) / ∫ p, Real.exp (Δ θ p) ∂R :=
    funext fun θ => integral_swirl hβ E v x θ η (hF θ)
  rw [he]
  refine hq'.congr_deriv ?_
  rw [hZ0, hN0, integral_add (hF'.integrable R) (hFs.integrable R)]
  change _ = ∫ p, F' p ∂R + (∫ p, F 0 p * score β s E v x η p ∂R -
    (∫ p, F 0 p ∂R) * ∫ p, score β s E v x η p ∂R)
  ring

/-- The change of the score at `x` in the quadrant angle at `y`. -/
def scoreSlope (β s : ℝ) (E : Axes N) (v : Option (Finset Site)) (x y : Site)
    (η : SpinConfiguration N) (p : Tables) : ℝ :=
  (if x = y then -(amplitude E.q η x * tension β s v (amplitude E.q η) x p.2) -
      amplitude E.p η x * tension β s v (amplitude E.p η) x p.1 else 0) +
    if y ∈ adjacent x ∧ (Free v x ∨ Free v y) then
      β * (amplitude E.p η x * amplitude E.p η y * (sign (p.2 x) * sign (p.2 y)) +
        amplitude E.q η x * amplitude E.q η y * (sign (p.1 x) * sign (p.1 y))) else 0

/-- The first derivative of the logarithm of the density of the angles. -/
def drift (β s : ℝ) (E : Axes N) (v : Option (Finset Site)) (x : Site)
    (η : SpinConfiguration N) : ℝ := ∫ p, score β s E v x η p ∂pairLaw β s E v η

/-- The second derivatives of the logarithm of the density of the angles. -/
def curvature (β s : ℝ) (E : Axes N) (v : Option (Finset Site)) (x y : Site)
    (η : SpinConfiguration N) : ℝ :=
  ∫ p, scoreSlope β s E v x y η p ∂pairLaw β s E v η +
    (∫ p, score β s E v x η p * score β s E v y η p ∂pairLaw β s E v η -
      drift β s E v x η * drift β s E v y η)

theorem hasDerivAt_score (v : Option (Finset Site)) (x : Site) (hp : 0 < ⟪E.p, (η y).val⟫_ℝ)
    (hq : 0 < ⟪E.q, (η y).val⟫_ℝ) (p : Tables) :
    HasDerivAt (fun θ => score β s E v x (swirlAt E y θ η) p) (scoreSlope β s E v x y η p) 0 := by
  have ha : amplitude E.p η y = ⟪E.p, (η y).val⟫_ℝ := abs_of_pos hp
  have hb : amplitude E.q η y = ⟪E.q, (η y).val⟫_ℝ := abs_of_pos hq
  have hA (z : Site) : HasDerivAt (fun θ => amplitude E.p (swirlAt E y θ η) z)
      (if z = y then -amplitude E.q η y else 0) 0 := by
    simp only [amplitude_swirlAt]
    by_cases h : z = y
    · subst h
      simpa only [Function.update_self, ite_true, hb] using hasDerivAt_p_swirl E (η z) hp
    · simpa only [Function.update_of_ne h, h, ite_false] using hasDerivAt_const 0 _
  have hB (z : Site) : HasDerivAt (fun θ => amplitude E.q (swirlAt E y θ η) z)
      (if z = y then amplitude E.p η y else 0) 0 := by
    simp only [amplitude_swirlAt]
    by_cases h : z = y
    · subst h
      simpa only [Function.update_self, ite_true, ha] using hasDerivAt_q_swirl E (η z) hq
    · simpa only [Function.update_of_ne h, h, ite_false] using hasDerivAt_const 0 _
  have hT {a : ℝ → Site → ℝ} {a' : Site → ℝ} (h : ∀ z, HasDerivAt (fun θ => a θ z) (a' z) 0)
      (ω : Site → Bool) : HasDerivAt (fun θ => tension β s v (a θ) x ω)
        (sign (ω x) * (β * ∑ z ∈ adjacent x,
          if Free v x ∨ Free v z then a' z * sign (ω z) else 0)) 0 := by
    refine ((HasDerivAt.fun_sum fun z _ => ?_).const_mul β).const_add _ |>.const_mul _
    split_ifs
    · exact (h z).mul_const _
    · exact hasDerivAt_const 0 _
  have h1 := ((hA x).fun_mul (hT hB p.2)).fun_sub ((hB x).fun_mul (hT hA p.1))
  refine h1.congr_deriv ?_
  have hs (c : ℝ) (ω : Site → Bool) : ∑ z ∈ adjacent x, (if Free v x ∨ Free v z then
      (if z = y then c else 0) * sign (ω z) else 0) =
      if y ∈ adjacent x ∧ (Free v x ∨ Free v y) then c * sign (ω y) else 0 := by
    have h2 (z : Site) : (if Free v x ∨ Free v z then (if z = y then c else 0) * sign (ω z) else 0) =
        if z = y then (if Free v x ∨ Free v y then c * sign (ω y) else 0) else 0 := by
      by_cases h : z = y
      · subst h; simp
      · simp [h]
    simp only [h2, Finset.sum_ite_eq']
    by_cases h : y ∈ adjacent x <;> simp [h]
  simp only [hs, swirlAt_zero, scoreSlope]
  by_cases h : x = y
  · subst h
    have hn : x ∉ adjacent x := QFTModel.ONModel3D.StatisticalMechanics.Directional.not_adjacent x
    simp only [hn, false_and, ite_true, ite_false]
    ring
  · simp only [h, ite_false]
    split_ifs <;> ring

/-- The second derivatives of the logarithm of the density. -/
theorem hasDerivAt_drift (hβ : 0 ≤ β) (v : Option (Finset Site)) (x : Site)
    (hp : 0 < ⟪E.p, (η y).val⟫_ℝ) (hq : 0 < ⟪E.q, (η y).val⟫_ℝ) :
    HasDerivAt (fun θ => drift β s E v x (swirlAt E y θ η)) (curvature β s E v x y η) 0 := by
  have h := hasDerivAt_pair (s := s) hβ v hp hq (F := fun θ => score β s E v x (swirlAt E y θ η))
    (fun θ => reads_score β s E v x _) (hasDerivAt_score v x hp hq)
  simp only [swirlAt_zero] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
