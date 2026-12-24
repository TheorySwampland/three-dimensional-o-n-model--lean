module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Definition

/-! The derivative of a Fourier integral of a circle system in one radius moves a
unit of charge across an edge in both directions. With the rotation of one angle
this replaces the disclosure of traces in uniform-phase-diagram/arm/diagonal.md,
lines 36–70. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open MeasureTheory PhaseDiagram Function

theorem re_mul_re (a b : Circle) : XY.re a * XY.re b = 1 / 2 * (XY.re (a * b) + XY.re (a / b)) := by
  rw [XY.real_mul, XY.real_div]
  ring

theorem im_mul_im' (a b : Circle) : XY.im a * XY.im b = 1 / 2 * (XY.re (a / b) - XY.re (a * b)) := by
  rw [XY.real_mul, XY.real_div]
  ring

theorem re_ratio_comm (a b : Circle) : XY.re (a / b) = XY.re (b / a) := by
  rw [XY.real_div, XY.real_div]
  ring

variable {V : Type} [Fintype V] [DecidableEq V] {B : V → V → ℝ}

theorem phase_ratio (r : V → ℤ) (x y : V) (z : V → Circle) :
    phase r z * (z x / z y) = phase (r + hop y x) z ∧
      phase r z / (z x / z y) = phase (r + hop x y) z := by
  constructor
  · rw [phase_add]
    change _ = phase r z * phase (hop y x) z
    rw [phase_hop]
  · rw [phase_add]
    change _ = phase r z * phase (hop x y) z
    rw [phase_hop, div_eq_mul_inv, inv_div]

/-- The energy is affine in one radius. -/
theorem energy_update (hB : Coupling B) (R : V → ℝ) (x : V) (s : ℝ) (z : V → Circle) :
    energy B (update R x s) z = energy B (update R x 0) z +
      s * ∑ y, B x y * R y * XY.re (z x / z y) := by
  let K (a b : V) : ℝ := B a b * XY.re (z a / z b)
  let R₀ := update R x 0
  have hK (a b : V) : K a b = K b a := by
    change B a b * _ = B b a * _
    rw [hB.symm a b, re_ratio_comm]
  have hx : K x x = 0 := by
    change B x x * _ = 0
    rw [hB.loop, zero_mul]
  have hu (a : V) : update R x s a = R₀ a + s * (if a = x then 1 else 0) := by
    by_cases h : a = x
    · subst h
      simp [R₀]
    · simp [R₀, h]
  have h1 (Q : V → ℝ) : energy B Q z = 1 / 2 * ∑ a, ∑ b, K a b * (Q a * Q b) := by
    rw [energy]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change B a b * (Q a * Q b) * XY.re (z a / z b) = B a b * XY.re (z a / z b) * (Q a * Q b)
    ring
  have h2 : ∑ y, B x y * R y * XY.re (z x / z y) = ∑ y, K x y * R₀ y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : y = x
    · subst h
      rw [hx, hB.loop]
      ring
    · change _ = B x y * XY.re (z x / z y) * update R x 0 y
      rw [update_of_ne h]
      ring
  have h3 : ∑ a, ∑ b, K a b * (update R x s a * update R x s b) =
      (∑ a, ∑ b, K a b * (R₀ a * R₀ b)) + s * (∑ b, K x b * R₀ b) + s * (∑ a, K a x * R₀ a) +
        s ^ 2 * K x x := by
    have h4 (a b : V) : K a b * (update R x s a * update R x s b) = K a b * (R₀ a * R₀ b) +
        s * (if a = x then K a b * R₀ b else 0) + s * (if b = x then K a b * R₀ a else 0) +
          s ^ 2 * (if a = x then (if b = x then K a b else 0) else 0) := by
      rw [hu, hu]
      by_cases ha : a = x <;> by_cases hb : b = x <;> simp only [ha, hb, ite_true, ite_false] <;> ring
    simp only [h4, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      · congr 2
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => by simp
      · congr 1
        exact Finset.sum_congr rfl fun a _ => by simp
    · congr 1
      rw [Finset.sum_eq_single x (fun a _ ha => by simp [ha]) (fun h => (h (Finset.mem_univ x)).elim)]
      simp
  have h5 : ∑ a, K a x * R₀ a = ∑ b, K x b * R₀ b :=
    Finset.sum_congr rfl fun a _ => by rw [hK]
  rw [h1, h1, h2, h3, h5, hx]
  ring

omit [DecidableEq V] in
/-- Linear combinations of characters under the integral. -/
theorem integral_pair (R : V → ℝ) (c : V → ℝ) (p q : V → V → ℤ) (ε : ℝ) :
    ∫ z, ∑ y, c y * (1 / 2 * (XY.re (phase (p y) z) * Real.exp (energy B R z) +
      ε * (XY.re (phase (q y) z) * Real.exp (energy B R z)))) ∂XY.product V =
        ∑ y, c y * (1 / 2 * (value B (p y) R + ε * value B (q y) R)) := by
  have hc (q : V → ℤ) : Continuous fun z => XY.re (phase q z) * Real.exp (energy B R z) :=
    (continuous_phase q).mul ((continuous_energy B).comp
      (continuous_const.prodMk continuous_id)).rexp
  have h1 := integral_finsetSum (μ := XY.product V) Finset.univ
    (f := fun y z => c y * (1 / 2 * (XY.re (phase (p y) z) * Real.exp (energy B R z) +
      ε * (XY.re (phase (q y) z) * Real.exp (energy B R z)))))
    fun y _ => integrable (continuous_const.mul (continuous_const.mul
      ((hc (p y)).add (continuous_const.mul (hc (q y))))))
  refine h1.trans (Finset.sum_congr rfl fun y _ => ?_)
  have h2 := integral_add (integrable (hc (p y))) (integrable (continuous_const.mul (hc (q y)))
    (F := fun z => ε * (XY.re (phase (q y) z) * Real.exp (energy B R z))))
  rw [integral_const_mul, integral_const_mul, h2, integral_const_mul]
  rfl

/-- The derivative in one radius. -/
theorem hasDerivAt_value (hB : Coupling B) (r : V → ℤ) (R : V → ℝ) (x : V) (s : ℝ) :
    HasDerivAt (fun t => value B r (update R x t))
      (∑ y, B x y * R y * (1 / 2 * (value B (r + hop x y) (update R x s) +
        value B (r + hop y x) (update R x s)))) s := by
  let D (z : V → Circle) : ℝ := ∑ y, B x y * R y * XY.re (z x / z y)
  have hD : Continuous D := continuous_finsetSum _ fun y _ =>
    continuous_const.mul (continuous_ratio x y)
  have hu : Continuous fun p : ℝ × (V → Circle) => energy B (update R x p.1) p.2 :=
    (continuous_energy B).comp ((continuous_const.update x continuous_fst).prodMk continuous_snd)
  have h := Infrared.hasDerivAt_integral_compact (μ := XY.product V)
    (fun t z => XY.re (phase r z) * Real.exp (energy B (update R x t) z))
    (fun t z => XY.re (phase r z) * (Real.exp (energy B (update R x t) z) * D z))
    (fun t => (continuous_phase r).mul (hu.comp (continuous_const.prodMk continuous_id)).rexp)
    (((continuous_phase r).comp continuous_snd).mul (hu.rexp.mul (hD.comp continuous_snd)))
    (fun t z => by
      have h1 : HasDerivAt (fun q => energy B (update R x q) z) (D z) t := by
        have h2 : (fun q => energy B (update R x q) z) =
            fun q => energy B (update R x 0) z + q * D z := funext fun q => energy_update hB R x q z
        rw [h2]
        exact (((hasDerivAt_id t).mul_const (D z)).const_add _).congr_deriv (one_mul _)
      exact h1.exp.const_mul _) s
  refine h.congr_deriv ?_
  have h2 (z : V → Circle) : XY.re (phase r z) * (Real.exp (energy B (update R x s) z) * D z) =
      ∑ y, B x y * R y * (1 / 2 * (XY.re (phase (r + hop x y) z) *
        Real.exp (energy B (update R x s) z) + 1 * (XY.re (phase (r + hop y x) z) *
          Real.exp (energy B (update R x s) z)))) := by
    rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h3 := re_mul_re (phase r z) (z x / z y)
    rw [(phase_ratio r x y z).1, (phase_ratio r x y z).2] at h3
    linear_combination (Real.exp (energy B (update R x s) z) * (B x y * R y)) * h3
  simp only [h2]
  rw [integral_pair]
  simp only [one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
