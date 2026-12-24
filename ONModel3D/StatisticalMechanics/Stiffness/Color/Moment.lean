module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The derivatives of the mean signs and of the two-point functions in the
amplitude at one site, for every environment. The mean sign vanishes with its
own amplitude and is at most a multiple of it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory Function
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Directional (adjacent)
open scoped Topology

variable {β s : ℝ} {a : Site → ℝ} {x y : Site}

theorem integral_mul_torque (β s : ℝ) (a : Site → ℝ) (x : Site) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) :
    ∫ ω, F ω * torque β s a x ω ∂(Frozen.law β s a).toMeasure =
      s * ∫ ω, F ω * sign (ω x) ∂(Frozen.law β s a).toMeasure +
        β * ∑ z ∈ adjacent x, a z *
          ∫ ω, F ω * (sign (ω x) * sign (ω z)) ∂(Frozen.law β s a).toMeasure := by
  have h0 : Integrable (fun ω => F ω * sign (ω x)) (Frozen.law β s a).toMeasure :=
    integrable_law β s a (hF.mul (Frozen.continuous_sign x))
  have h1 (z : Site) : Integrable (fun ω => F ω * (sign (ω x) * sign (ω z)))
      (Frozen.law β s a).toMeasure := integrable_law β s a (hF.mul (continuous_pair x z))
  have he (ω : Site → Bool) : F ω * torque β s a x ω = s * (F ω * sign (ω x)) +
      β * ∑ z ∈ adjacent x, a z * (F ω * (sign (ω x) * sign (ω z))) := by
    rw [torque, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun z _ => by ring)
  simp only [he]
  rw [integral_add (h0.const_mul s) ((integrable_finsetSum _ fun z _ =>
    (h1 z).const_mul (a z)).const_mul β), integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun z _ => (h1 z).const_mul (a z)]
  simp only [integral_const_mul]

theorem force_eq (β s : ℝ) (a : Site → ℝ) (x : Site) :
    force β s a x = ∫ ω, torque β s a x ω ∂(Frozen.law β s a).toMeasure := by
  have h := integral_mul_torque β s a x (F := fun _ => 1) continuous_const
  simp only [one_mul] at h
  exact h.symm

theorem response_eq (β s : ℝ) (a : Site → ℝ) (x y : Site) : response β s a x y =
    (∫ ω, sign (ω y) * torque β s a x ω ∂(Frozen.law β s a).toMeasure) -
      magnet β s a y * force β s a x := rfl

private theorem sign_mul_self (b : Bool) : sign b * sign b = 1 := by rw [← sq, sign_sq]

/-- The change of a mean sign with its own amplitude. -/
theorem response_self (β s : ℝ) (a : Site → ℝ) (x : Site) : response β s a x x =
    s + β * ∑ z ∈ adjacent x, height β s a z - magnet β s a x * force β s a x := by
  rw [response_eq, integral_mul_torque β s a x (Frozen.continuous_sign x)]
  simp only [← mul_assoc, sign_mul_self, one_mul, integral_const, probReal_univ, one_smul, mul_one]
  rfl

theorem hasDerivAt_magnet (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (s : ℝ) (hx : 0 < a x) (y : Site) :
    HasDerivAt (fun t => magnet β s (update a x t) y) (response β s a x y) (a x) := by
  rw [response_eq, force_eq]
  exact hasDerivAt_law hβ ha s hx (Frozen.continuous_sign y)

/-- The change of a two-point function with the amplitude at one of its sites. -/
theorem hasDerivAt_correlation (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (s : ℝ) (hx : 0 < a x)
    (y : Site) : HasDerivAt (fun t => correlation β s (update a x t) x y)
      (s * magnet β s a y + β * ∑ z ∈ adjacent x, a z * correlation β s a z y -
        correlation β s a x y * force β s a x) (a x) := by
  have h := hasDerivAt_law hβ ha s hx (continuous_pair x y)
  rw [integral_mul_torque β s a x (continuous_pair x y), ← force_eq] at h
  refine h.congr_deriv ?_
  have h1 (ω : Site → Bool) : sign (ω x) * sign (ω y) * sign (ω x) = sign (ω y) := by
    rw [mul_right_comm, sign_mul_self, one_mul]
  have h2 (z : Site) (ω : Site → Bool) :
      sign (ω x) * sign (ω y) * (sign (ω x) * sign (ω z)) = sign (ω z) * sign (ω y) := by
    rw [mul_mul_mul_comm, sign_mul_self, one_mul, mul_comm]
  simp only [h1, h2]
  rfl

theorem force_nonneg (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x : Site) :
    0 ≤ force β s a x :=
  add_nonneg (mul_nonneg hs (magnet_nonneg hβ hs ha x)) (mul_nonneg hβ
    (Finset.sum_nonneg fun z _ => mul_nonneg (ha z) (correlation_nonneg hβ hs ha x z)))

theorem force_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x : Site) :
    force β s a x ≤ s + β * ∑ z ∈ adjacent x, a z := by
  rw [force_eq]
  exact (le_abs_self _).trans (abs_integral_law_le (abs_torque_le hβ hs ha x))

theorem height_nonneg (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x : Site) :
    0 ≤ height β s a x := mul_nonneg (ha x) (magnet_nonneg hβ hs ha x)

theorem height_le (ha : ∀ x, 0 ≤ a x) (x : Site) : height β s a x ≤ a x :=
  mul_le_of_le_one_right (ha x) (magnet_le_one β s a x)

/-- The mean sign increases with every amplitude. -/
theorem response_nonneg (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (hx : 0 < a x)
    (y : Site) : 0 ≤ response β s a x y := by
  have h := hasDerivAt_magnet hβ ha s hx y
  have hsub : Set.Ioi (a x) ⊆ {a x}ᶜ := fun t ht => ne_of_gt (Set.mem_Ioi.mp ht)
  refine ge_of_tendsto (h.tendsto_slope.mono_left (nhdsWithin_mono _ hsub)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : a x < t := ht
  rw [slope_def_field, update_eq_self]
  refine div_nonneg (sub_nonneg.mpr (magnet_mono hβ hs le_rfl ha (fun z => ?_) y))
    (sub_nonneg.mpr ht'.le)
  by_cases hz : z = x
  · subst hz
    simpa using ht'.le
  · simp [hz]

theorem magnet_zero (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (s : ℝ) (hx : a x = 0) :
    magnet β s a x = 0 := by
  refine tendsto_nhds_unique (tendsto_plusBox hβ ha s (Frozen.continuous_sign x))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop {x}] with Λ hΛ
  have hm : x ∈ Λ := hΛ (Finset.mem_singleton_self x)
  rw [plusBox_sign hm, Mark.signMean, Mark.signSum_zero (i := ⟨x, hm⟩) (fun u => ?_) hx, zero_div]
  simp [word_single]

/-- The mean sign is at most its amplitude times the total field. -/
theorem magnet_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x : Site) :
    magnet β s a x ≤ (s + β * ∑ z ∈ adjacent x, a z) * a x := by
  let f (t : ℝ) := magnet β s (update a x t) x
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (response β s (update a x t) x x) t := by
    have h := hasDerivAt_magnet hβ (update_nonneg ha ht.le) s (a := update a x t) (x := x)
      (by simpa using ht) x
    simpa only [update_idem, update_self] using h
  have hle (t : ℝ) (ht : 0 < t) :
      response β s (update a x t) x x ≤ s + β * ∑ z ∈ adjacent x, a z := by
    have hn := update_nonneg (x := x) ha ht.le
    rw [response_self]
    refine (sub_le_self _ (mul_nonneg (magnet_nonneg hβ hs hn x) (force_nonneg hβ hs hn x))).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz => ?_) hβ))
    refine (height_le hn z).trans_eq (update_of_ne ?_ _ _)
    rintro rfl
    exact Directional.not_adjacent _ hz
  have hm := (convex_Ici (0:ℝ)).image_sub_le_mul_sub_of_deriv_le (f := f)
    (continuousOn_law hβ ha s x (Frozen.continuous_sign x))
    (fun t ht => by
      rw [interior_Ici] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt)
    (C := s + β * ∑ z ∈ adjacent x, a z) (fun t ht => by
      rw [interior_Ici] at ht
      rw [(hd t ht).deriv]
      exact hle t ht) 0 (Set.self_mem_Ici) (a x) (ha x) (ha x)
  have h0 : f 0 = 0 := magnet_zero hβ (update_nonneg ha le_rfl) s (update_self _ _ _)
  have h1 : f (a x) = magnet β s a x := by simp only [f, update_eq_self]
  rwa [h0, h1, sub_zero, sub_zero] at hm

theorem sum_adjacent_le (ha : ∀ x, a x ≤ 1) (x : Site) : ∑ z ∈ adjacent x, a z ≤ 6 := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun z _ => ha z).trans ?_
  rw [nsmul_eq_mul, mul_one]
  exact_mod_cast Directional.card_adjacent x

theorem magnet_le_amplitude (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1)
    (x : Site) : magnet β s a x ≤ (s + 6 * β) * a x := by
  refine (magnet_le hβ hs (fun x => (ha x).1) x).trans (mul_le_mul_of_nonneg_right ?_ (ha x).1)
  rw [mul_comm 6 β]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_adjacent_le (fun x => (ha x).2) x) hβ)

theorem mul_tanh_le {b t : ℝ} (hb : 0 ≤ b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t * Real.tanh b ≤ Real.tanh (b * t) := by
  have hd (u : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh u ^ 2) u := by
    have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
    have he : Real.tanh = fun u => Real.sinh u / Real.cosh u :=
      funext fun u => Real.tanh_eq_sinh_div_cosh u
    rw [he]
    refine h.congr_deriv ?_
    rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]
  have hc : ConcaveOn ℝ (Set.Ici 0) Real.tanh := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt) ?_
    intro u hu v hv huv
    rw [interior_Ici] at hu hv
    rw [(hd u).deriv, (hd v).deriv]
    refine one_div_le_one_div_of_le (pow_pos (Real.cosh_pos _) 2)
      (pow_le_pow_left₀ (Real.cosh_pos _).le ?_ 2)
    rwa [Real.cosh_le_cosh, abs_of_pos hu, abs_of_pos hv]
  have h := hc.2 (Set.mem_Ici.mpr hb) (Set.self_mem_Ici (a := (0:ℝ))) ht.1
    (sub_nonneg.mpr ht.2) (by ring)
  simpa [mul_comm] using h

/-- The conditional mean passes from a site to its neighbours,
continuity/road.md, section 2. -/
theorem height_neighbour (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1)
    (h : y ∈ adjacent x) :
    Real.tanh β * a x ^ 2 * height β s a y ≤ height β s a x := by
  have h0 := fun x => (ha x).1
  have h1 := tanh_mul_magnet_le (s := s) hβ hs h0 h
  have h2 := mul_tanh_le hβ (t := a x * a y)
    ⟨mul_nonneg (h0 x) (h0 y), (mul_le_of_le_one_right (h0 x) (ha y).2).trans (ha x).2⟩
  have h3 := (mul_le_mul_of_nonneg_right h2 (magnet_nonneg hβ hs h0 y)).trans h1
  rw [height, height]
  calc _ = a x * (a x * a y * Real.tanh β * magnet β s a y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (h0 x)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
