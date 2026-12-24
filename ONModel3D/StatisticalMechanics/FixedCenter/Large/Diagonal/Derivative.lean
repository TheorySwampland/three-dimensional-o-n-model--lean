module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Definition
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Ward

/-! Two identities for the Fourier integrals of a circle system. The derivative
in one radius moves a unit of charge across an edge in both directions, and
the rotation of one angle gives the difference of the two directions. These
replace the disclosure of traces in uniform-phase-diagram/arm/diagonal.md, lines 36–70. -/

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

/-- Rotate the angle at `x` alone. -/
def turn (x : V) (t : ℝ) (z : V → Circle) : V → Circle := Pi.mulSingle x (Circle.exp t) * z

omit [Fintype V] in
theorem turn_self (x : V) (t : ℝ) (z : V → Circle) : turn x t z x = Circle.exp t * z x := by
  simp [turn]

omit [Fintype V] in
theorem turn_of_ne {x y : V} (h : y ≠ x) (t : ℝ) (z : V → Circle) : turn x t z y = z y := by
  simp [turn, Pi.mulSingle_eq_of_ne h]

omit [Fintype V] in
theorem continuous_turn (x : V) : Continuous fun p : ℝ × (V → Circle) => turn x p.1 p.2 := by
  refine continuous_pi fun y => ?_
  by_cases h : y = x
  · subst h
    simp only [turn_self]
    exact (Circle.exp.continuous.comp continuous_fst).mul
      ((continuous_apply y).comp continuous_snd)
  · simp only [turn_of_ne h]
    exact (continuous_apply y).comp continuous_snd

omit [DecidableEq V] in
theorem phase_apply (r : V → ℤ) (z : V → Circle) : phase r z = ∏ x, z x ^ r x := by
  let f : XY.Charge V →* Circle := ⟨⟨fun q => q z, rfl⟩, fun _ _ => rfl⟩
  change f (phase r) = _
  rw [phase, map_prod]
  exact Finset.prod_congr rfl fun x _ => map_zpow f _ _

theorem phase_turn (r : V → ℤ) (x : V) (t : ℝ) (z : V → Circle) :
    phase r (turn x t z) = Circle.exp (r x * t) * phase r z := by
  rw [turn, map_mul]
  congr 1
  rw [phase_apply, Finset.prod_eq_single x (fun y _ hy => by rw [Pi.mulSingle_eq_of_ne hy, one_zpow])
    (fun h => (h (Finset.mem_univ x)).elim), Pi.mulSingle_eq_same]
  exact (Circle.exp_zsmul t (r x)).symm.trans (by rw [zsmul_eq_mul])

theorem energy_turn (hB : Coupling B) (R : V → ℝ) (x : V) (t : ℝ) (z : V → Circle) :
    energy B R (turn x t z) = energy B (update R x 0) z +
      R x * ∑ y, B x y * R y * XY.re (Circle.exp t * (z x / z y)) := by
  have h := energy_update hB R x (R x) (turn x t z)
  rw [update_eq_self] at h
  rw [h]
  congr 1
  · rw [energy, energy]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases ha : a = x
    · subst ha
      simp
    · by_cases hb : b = x
      · subst hb
        simp
      · rw [turn_of_ne ha, turn_of_ne hb]
  · congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y = x
    · subst hy
      rw [hB.loop]
      ring
    · rw [turn_self, turn_of_ne hy, mul_div_assoc]

/-- The rotation of one angle. The sum of all charges moved away from `x` is the charge
at `x`. -/
theorem charge_value (hB : Coupling B) (r : V → ℤ) (R : V → ℝ) (x : V) :
    (r x : ℝ) * value B r R = R x * ∑ y, B x y * R y *
      (1 / 2 * (value B (r + hop x y) R - value B (r + hop y x) R)) := by
  let E (z : V → Circle) : ℝ := energy B R z
  let D (z : V → Circle) : ℝ := ∑ y, B x y * R y * XY.im (z x / z y)
  have hE : Continuous E := (continuous_energy B).comp (continuous_const.prodMk continuous_id)
  have hD : Continuous D := continuous_finsetSum _ fun y _ => continuous_const.mul
    (XY.continuous_im.comp ((continuous_apply x).div' (continuous_apply y)))
  have hi : Continuous fun z => XY.im (phase r z) :=
    XY.continuous_im.comp (map_continuous (phase r))
  let F (z : V → Circle) : ℝ := XY.im (phase r z) * Real.exp (E z)
  let G (z : V → Circle) : ℝ := r x * XY.re (phase r z) * Real.exp (E z) +
    XY.im (phase r z) * (Real.exp (E z) * (R x * -D z))
  have hF : Continuous F := hi.mul hE.rexp
  have hG1 : Continuous fun z => r x * XY.re (phase r z) * Real.exp (E z) :=
    (continuous_const.mul (continuous_phase r)).mul hE.rexp
  have hG2 : Continuous fun z => XY.im (phase r z) * (Real.exp (E z) * (R x * -D z)) :=
    hi.mul (hE.rexp.mul (continuous_const.mul hD.neg))
  have hG : Continuous G := hG1.add hG2
  have hd (t : ℝ) (z : V → Circle) : HasDerivAt (fun q => F (turn x q z)) (G (turn x t z)) t := by
    have h1 : HasDerivAt (fun q => XY.im (phase r (turn x q z)))
        (r x * XY.re (phase r (turn x t z))) t := by
      simp only [phase_turn]
      have := (Plane.hasDerivAt_im (r x * t) (phase r z)).scomp t
        ((hasDerivAt_id t).const_mul (r x : ℝ))
      refine this.congr_deriv ?_
      rw [smul_eq_mul, mul_one]
    have h2 : HasDerivAt (fun q => E (turn x q z)) (R x * -D (turn x t z)) t := by
      have h3 : (fun q => E (turn x q z)) = fun q => energy B (update R x 0) z +
          R x * ∑ y, B x y * R y * XY.re (Circle.exp q * (z x / z y)) :=
        funext fun q => energy_turn hB R x q z
      rw [h3]
      have h4 := HasDerivAt.fun_sum (u := Finset.univ) (x := t)
        (A := fun y q => B x y * R y * XY.re (Circle.exp q * (z x / z y)))
        (A' := fun y => B x y * R y * -XY.im (Circle.exp t * (z x / z y)))
        fun y _ => (Plane.hasDerivAt_re t (z x / z y)).const_mul (B x y * R y)
      refine ((h4.const_mul (R x)).const_add _).congr_deriv ?_
      congr 1
      change _ = -∑ y, B x y * R y * XY.im (turn x t z x / turn x t z y)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y = x
      · subst hy
        rw [hB.loop]
        ring
      · rw [turn_self, turn_of_ne hy, mul_div_assoc]
        ring
    exact h1.mul h2.exp
  have h0 : ∫ z, G z ∂XY.product V = 0 := by
    have h := Infrared.hasDerivAt_integral_compact (μ := XY.product V)
      (fun t z => F (turn x t z)) (fun t z => G (turn x t z))
      (fun t => hF.comp ((continuous_turn x).comp (continuous_const.prodMk continuous_id)))
      (hG.comp (continuous_turn x)) hd 0
    have hc (t : ℝ) : (∫ z, F (turn x t z) ∂XY.product V) = ∫ z, F z ∂XY.product V :=
      integral_mul_left_eq_self (μ := XY.product V) F (Pi.mulSingle x (Circle.exp t))
    simp only [hc] at h
    have h1 (z : V → Circle) : turn x 0 z = z := by simp [turn]
    simp only [h1] at h
    exact h.unique (hasDerivAt_const _ _)
  have h1 := (integral_add (integrable hG1) (integrable hG2)).symm.trans h0
  have h2 (z : V → Circle) : XY.im (phase r z) * (Real.exp (E z) * (R x * -D z)) =
      -(R x * ∑ y, B x y * R y * (1 / 2 * (XY.re (phase (r + hop x y) z) * Real.exp (E z) +
        -1 * (XY.re (phase (r + hop y x) z) * Real.exp (E z))))) := by
    have h3 : XY.im (phase r z) * Real.exp (E z) * D z = ∑ y, B x y * R y *
        (1 / 2 * (XY.re (phase (r + hop x y) z) * Real.exp (E z) +
          -1 * (XY.re (phase (r + hop y x) z) * Real.exp (E z)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h4 := im_mul_im' (phase r z) (z x / z y)
      rw [(phase_ratio r x y z).1, (phase_ratio r x y z).2] at h4
      linear_combination (Real.exp (E z) * (B x y * R y)) * h4
    rw [← h3]
    ring
  have h3 (z : V → Circle) : r x * XY.re (phase r z) * Real.exp (E z) =
      r x * (XY.re (phase r z) * Real.exp (energy B R z)) := mul_assoc _ _ _
  simp only [h2, h3] at h1
  rw [integral_neg, integral_const_mul, integral_const_mul, integral_pair] at h1
  have h4 : (r x : ℝ) * value B r R + -(R x * ∑ y, B x y * R y *
    (1 / 2 * (value B (r + hop x y) R + -1 * value B (r + hop y x) R))) = 0 := h1
  simp only [neg_one_mul, ← sub_eq_add_neg] at h4
  exact sub_eq_zero.mp h4

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
