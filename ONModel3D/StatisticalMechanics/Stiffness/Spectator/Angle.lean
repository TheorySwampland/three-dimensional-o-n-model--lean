module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Circle
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Single

/-! The integral over the angles of one plane in terms of closed loops. Each site
contributes a power of its radius divided by the number of matchings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal ComplexConjugate
open MeasureTheory PhaseDiagram FixedCenter.Large.Plane

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

/-- The powers of the radii divided by the matchings. -/
def radial (r : Option I → ℝ) (m : Option I → ℕ) : ℝ≥0∞ :=
  ∏ o, ENNReal.ofReal (r o) ^ (2 * m o) * ((m o).factorial : ℝ≥0∞)⁻¹

/-- The weight of an oriented edge with an imaginary rotation. -/
def dart (A a : E ⊕ I → ℝ) (d : (E ⊕ I) × Bool) : ℝ≥0∞ :=
  share (fun k => ENNReal.ofReal (A k)) d * ENNReal.ofReal (Real.exp (orient a d))

omit [DecidableEq I] in
theorem matchings_radial (r : Option I → ℝ) (m : Option I → ℕ) :
    matchings m * radial r m = ∏ o, ENNReal.ofReal (r o) ^ (2 * m o) := by
  rw [matchings, radial, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun o _ => ?_
  rw [mul_left_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (ENNReal.natCast_ne_top _), mul_one]

omit [Fintype E] [DecidableEq I] in
theorem monoValue_eq {r : Option I → ℝ} (h0 : ∀ o, 0 ≤ r o)
    {p : (Option I → ℕ) × (Option I → ℕ)} (hp : ∑ o, p.1 o = ∑ o, p.2 o) :
    ENNReal.ofReal (monoValue r p) = balance p * radial r p.1 := by
  by_cases h : p.1 = p.2
  · have hv : monoValue r p = ∏ o, r o ^ (2 * p.1 o) := by
      rw [monoValue, ite_eq_left fun i => congrFun h _]
      exact Finset.prod_congr rfl fun o _ => by rw [← h, two_mul]
    rw [hv, balance, ite_eq_left h, matchings_radial,
      ENNReal.ofReal_prod_of_nonneg fun o _ => pow_nonneg (h0 o) _]
    exact Finset.prod_congr rfl fun o _ => ENNReal.ofReal_pow (h0 o) _
  · have hc : ¬ ∀ i, p.1 (some i) = p.2 (some i) := by
      intro hc
      refine h (funext fun o => ?_)
      cases o with
      | some i => exact hc i
      | none =>
        simp only [Fintype.sum_option, hc] at hp
        exact Nat.add_right_cancel hp
    rw [monoValue, ite_eq_right hc, balance, ite_eq_right h, ENNReal.ofReal_zero, zero_mul]

omit [DecidableEq I] in
theorem exponent_angle (u v : E → I) (A a : E ⊕ I → ℝ) (r : Option I → ℝ) (x : I → Circle) :
    exponent (fun d : (E ⊕ I) × Bool => A d.1 / 2 * Real.exp (orient a d))
      (fun d x => ((r (source (head u) (tail v) d) : ℂ) * point x (source (head u) (tail v) d)) *
        ((r (target (head u) (tail v) d) : ℂ) * conj (point x (target (head u) (tail v) d)))) x =
      ∑ k, ((A k * (r (head u k) * r (tail v k)) : ℝ) : ℂ) * shifted (charge u v k) (a k) x := by
  rw [exponent, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hq : (charge u v k x : ℂ) = point x (head u k) * conj (point x (tail v k)) := by
    cases k with
    | inl e => simp [head, tail, point, div_eq_mul_inv, ← Circle.coe_inv_eq_conj]
    | inr i => simp [head, tail, point]
  rw [Fintype.sum_bool, shifted_eq, hq]
  simp only [source, target, orient, ite_true, Bool.false_eq_true, ite_false, map_mul,
    Complex.conj_conj]
  push_cast
  ring

/-- The twisted integral over the angles is a gas of loops. -/
theorem angle_loops (u v : E → I) {A : E ⊕ I → ℝ} (hA : ∀ k, 0 ≤ A k) (a : E ⊕ I → ℝ)
    {r : Option I → ℝ} (h0 : ∀ o, 0 ≤ r o) (h1 : ∀ o, r o ≤ 1) :
    ENNReal.ofReal (tablePartition (charge u v)
      (fun k => A k * (r (head u k) * r (tail v k))) a).re =
      soup (loopVisits (source (head u) (tail v)))
        (loopWeight (source (head u) (tail v)) (target (head u) (tail v)) (dart A a))
          (radial r) 0 := by
  let s := source (head u) (tail v)
  let t := target (head u) (tail v)
  let w (d : (E ⊕ I) × Bool) : ℝ := A d.1 / 2 * Real.exp (orient a d)
  let χ (d : (E ⊕ I) × Bool) (x : I → Circle) : ℂ :=
    ((r (s d) : ℂ) * point x (s d)) * ((r (t d) : ℂ) * conj (point x (t d)))
  have hw (d : (E ⊕ I) × Bool) : 0 ≤ w d :=
    mul_nonneg (div_nonneg (hA _) zero_le_two) (Real.exp_pos _).le
  have hc (d : (E ⊕ I) × Bool) : Continuous (χ d) :=
    (continuous_const.mul (continuous_point _)).mul
      (continuous_const.mul (Complex.continuous_conj.comp (continuous_point _)))
  have hb (d : (E ⊕ I) × Bool) (x : I → Circle) : ‖χ d x‖ ≤ 1 := by
    simp only [χ, norm_mul, Complex.norm_conj, norm_point, Complex.norm_real,
      Real.norm_of_nonneg (h0 _), mul_one]
    exact (mul_le_of_le_one_left (h0 _) (h1 _)).trans (h1 _)
  have hs (p : (Option I → ℕ) × (Option I → ℕ)) (d : (E ⊕ I) × Bool) (x : I → Circle) :
      mono r (p + dartCount s t d) x = mono r p x * χ d x := by
    rw [mono_add]
    refine congrArg (mono r p x * ·) ?_
    have hu (f : Option I → ℂ) (y : Option I) : ∏ o, f o ^ unit y o = f y := by
      rw [Finset.prod_eq_single y (fun o _ ho => by simp [unit, ho])
        fun h => absurd (Finset.mem_univ _) h]
      simp [unit]
    simp only [mono, dartCount, Finset.prod_mul_distrib, hu, χ]
  have hv (p : (Option I → ℕ) × (Option I → ℕ)) : 0 ≤ monoValue r p := by
    rw [monoValue]
    split_ifs
    · exact Finset.prod_nonneg fun o _ => pow_nonneg (h0 o) _
    · exact le_rfl
  have h := soup_character (ν := XY.product I) hw (fun d => (hc d).measurable)
    (fun p => (continuous_mono r p).measurable) hb (norm_mono_le h0 h1) hs hv
      (integral_mono_value r) 0
  have he : (∫ x, mono r 0 x * Complex.exp (exponent w χ x) ∂XY.product I) =
      tablePartition (charge u v) (fun k => A k * (r (head u k) * r (tail v k))) a := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h1 : mono r 0 x = 1 := by simp [mono]
    change mono r 0 x * _ = _
    rw [h1, one_mul, tableWeight]
    exact congrArg Complex.exp (exponent_angle u v A a r x)
  have hd (d : (E ⊕ I) × Bool) : ENNReal.ofReal (w d) = dart A a d := by
    rw [ENNReal.ofReal_mul (div_nonneg (hA _) zero_le_two), dart, share, div_eq_inv_mul,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  rw [← he, ← h, ← soup_directed]
  simp only [hd]
  refine soup_congr_reach (P := fun p => ∑ o, p.1 o = ∑ o, p.2 o) (by simp) (fun p d _ hp => ?_)
    fun p hp => monoValue_eq h0 hp
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib, hp, dartCount]
  simp [unit]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
