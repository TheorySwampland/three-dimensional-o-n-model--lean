module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Angle
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Kernel

/-! The divergence identity of the quadrant angles,
continuity/scalar-variance/transport.md, (2). The two marked functions are
multiplied at each site, and the terms of every edge cancel in the sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function MeasureTheory FixedCenter.Large.Wick

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {ℓ r d e ρ : V → ℝ}

/-- The amplitude on the first axis. -/
def first (ρ t : V → ℝ) (i : V) : ℝ := ρ i * Real.cos (t i)

/-- The amplitude on the second axis. -/
def second (ρ t : V → ℝ) (i : V) : ℝ := ρ i * Real.sin (t i)

omit [Fintype V] [DecidableEq V] in
theorem continuous_first (ρ : V → ℝ) : Continuous (first ρ) := by
  unfold first
  fun_prop

omit [Fintype V] [DecidableEq V] in
theorem continuous_second (ρ : V → ℝ) : Continuous (second ρ) := by
  unfold second
  fun_prop

omit [Fintype V] in
theorem first_update (ρ t : V → ℝ) (i : V) (s : ℝ) :
    first ρ (update t i s) = update (first ρ t) i (ρ i * Real.cos s) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [first]
  · simp [first, h]

omit [Fintype V] in
theorem second_update (ρ t : V → ℝ) (i : V) (s : ℝ) :
    second ρ (update t i s) = update (second ρ t) i (ρ i * Real.sin s) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [second]
  · simp [second, h]

/-- The density of the angles, up to normalization. -/
def angleWeight (J : V → V → ℝ) (ℓ r ρ t : V → ℝ) : ℝ :=
  mass J ℓ (first ρ t) * mass J r (second ρ t)

theorem angleWeight_pos (t : V → ℝ) : 0 < angleWeight J ℓ r ρ t := mul_pos (mass_pos _) (mass_pos _)

theorem continuous_angleWeight : Continuous (angleWeight J ℓ r ρ) :=
  (continuous_mass.comp (continuous_first ρ)).mul (continuous_mass.comp (continuous_second ρ))

/-- The rate of a marked function written with the marked functions. -/
def climb (J : V → V → ℝ) (ℓ d : V → ℝ) (i : V) (a : V → ℝ) : ℝ :=
  d i * mass J ℓ a + ∑ j, J i j * (a j * marked J ℓ d j a)

theorem continuous_climb (i : V) : Continuous (climb J ℓ d i) :=
  (continuous_const.mul continuous_mass).add (continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((continuous_apply j).mul (continuous_marked j)))

/-- The product of the marked functions at one site. -/
def flow (J : V → V → ℝ) (ℓ r d e ρ : V → ℝ) (i : V) (t : V → ℝ) : ℝ :=
  marked J ℓ d i (first ρ t) * marked J r e i (second ρ t)

/-- The derivative of the product in its own angle. -/
def flowSlope (J : V → V → ℝ) (ℓ r d e ρ : V → ℝ) (i : V) (t : V → ℝ) : ℝ :=
  -(second ρ t i * climb J ℓ d i (first ρ t) * marked J r e i (second ρ t)) +
    marked J ℓ d i (first ρ t) * (first ρ t i * climb J r e i (second ρ t))

theorem continuous_flow (i : V) : Continuous (flow J ℓ r d e ρ i) :=
  ((continuous_marked i).comp (continuous_first ρ)).mul
    ((continuous_marked i).comp (continuous_second ρ))

theorem continuous_flowSlope (i : V) : Continuous (flowSlope J ℓ r d e ρ i) := by
  have c1 := continuous_first ρ
  have c2 := continuous_second ρ
  have x1 : Continuous fun t => first ρ t i := (continuous_apply i).comp c1
  have x2 : Continuous fun t => second ρ t i := (continuous_apply i).comp c2
  exact ((x2.mul ((continuous_climb i).comp c1)).mul ((continuous_marked i).comp c2)).neg.add
    (((continuous_marked i).comp c1).mul (x1.mul ((continuous_climb i).comp c2)))

theorem hasDerivAt_flow (i : V) (t : V → ℝ) :
    HasDerivAt (fun s => flow J ℓ r d e ρ i (update t i s)) (flowSlope J ℓ r d e ρ i t) (t i) := by
  have h1 := hasDerivAt_marked (J := J) (ℓ := ℓ) (d := d) i (first ρ t)
  have h2 := hasDerivAt_marked (J := J) (ℓ := r) (d := e) i (second ρ t)
  have c1 : HasDerivAt (fun s => ρ i * Real.cos s) (-(second ρ t i)) (t i) :=
    ((Real.hasDerivAt_cos (t i)).const_mul (ρ i)).congr_deriv (by rw [second]; ring)
  have c2 : HasDerivAt (fun s => ρ i * Real.sin s) (first ρ t i) (t i) :=
    (Real.hasDerivAt_sin (t i)).const_mul (ρ i)
  have h3 := HasDerivAt.comp (t i) (h := fun s => ρ i * Real.cos s) h1 c1
  have h4 := HasDerivAt.comp (t i) (h := fun s => ρ i * Real.sin s) h2 c2
  have h5 := h3.fun_mul h4
  simp only [comp_apply] at h5
  have e1 : update (first ρ t) i (ρ i * Real.cos (t i)) = first ρ t := update_eq_self i _
  have e2 : update (second ρ t) i (ρ i * Real.sin (t i)) = second ρ t := update_eq_self i _
  rw [e1, e2] at h5
  simp only [flow, first_update, second_update]
  refine h5.congr_deriv ?_
  simp only [flowSlope, climb]
  ring

theorem flow_zero {i : V} {t : V → ℝ} (h : t i = 0) : flow J ℓ r d e ρ i t = 0 := by
  rw [flow, marked_zero (d := e) (show second ρ t i = 0 by simp [second, h]), mul_zero]

theorem flow_half {i : V} {t : V → ℝ} (h : t i = Real.pi / 2) : flow J ℓ r d e ρ i t = 0 := by
  rw [flow, marked_zero (d := d) (show first ρ t i = 0 by simp [first, h]), zero_mul]

/-- The terms of the edges cancel. -/
theorem sum_flowSlope (hJ : ∀ x y, J x y = J y x) (t : V → ℝ) :
    ∑ i, flowSlope J ℓ r d e ρ i t =
      ∑ i, (first ρ t i * marked J ℓ d i (first ρ t) * (e i * mass J r (second ρ t)) -
        d i * mass J ℓ (first ρ t) * (second ρ t i * marked J r e i (second ρ t))) := by
  let a := first ρ t
  let b := second ρ t
  let P (i : V) := marked J ℓ d i a
  let Q (i : V) := marked J r e i b
  have h : ∑ i, b i * (∑ j, J i j * (a j * P j)) * Q i =
      ∑ i, P i * (a i * ∑ j, J i j * (b j * Q j)) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hJ j i]
    ring
  have h1 (i : V) : flowSlope J ℓ r d e ρ i t =
      (a i * P i * (e i * mass J r b) - d i * mass J ℓ a * (b i * Q i)) +
        (P i * (a i * ∑ j, J i j * (b j * Q j)) - b i * (∑ j, J i j * (a j * P j)) * Q i) := by
    simp only [flowSlope, climb, a, b, P, Q]
    ring
  simp only [h1]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib (f := fun i => P i * _), h, sub_self, add_zero]

/-- The divergence identity (2) for the unnormalized density. -/
theorem integral_flow (hJ : ∀ x y, J x y = J y x) {F : (V → ℝ) → ℝ} {F' : V → (V → ℝ) → ℝ}
    (hF : Smooth F F') :
    ∫ t, ∑ i, flow J ℓ r d e ρ i t * F' i t ∂angles V =
      ∫ t, F t * ∑ i, (d i * mass J ℓ (first ρ t) * (second ρ t i * marked J r e i (second ρ t)) -
        first ρ t i * marked J ℓ d i (first ρ t) * (e i * mass J r (second ρ t))) ∂angles V := by
  have hs (i : V) : Smooth (flow J ℓ r d e ρ i) (fun j t => if j = i then flowSlope J ℓ r d e ρ i t
      else fderiv ℝ (flow J ℓ r d e ρ i) t (Pi.single j 1)) := by
    have hc : ContDiff ℝ 1 (flow J ℓ r d e ρ i) := by
      have q1 : ContDiff ℝ 1 (first ρ) := by unfold first; fun_prop
      have q2 : ContDiff ℝ 1 (second ρ) := by unfold second; fun_prop
      exact (((contDiff_marked i).of_le (by exact_mod_cast le_top)).comp q1).mul
        (((contDiff_marked i).of_le (by exact_mod_cast le_top)).comp q2)
    refine ⟨(continuous_flow i).continuousOn, fun j => ?_, fun j t _ _ => ?_⟩
    · split_ifs
      exacts [(continuous_flowSlope i).continuousOn,
        (contDiff_partial (n := 0) hc j).continuous.continuousOn]
    · split_ifs with h
      · subst h
        exact hasDerivAt_flow j t
      · exact hasDerivAt_partial hc j t
  have h1 (i : V) := (hF.mul (hs i)).integral_deriv i
    (fun t ht => by rw [flow_zero ht, mul_zero]) (fun t ht => by rw [flow_half ht, mul_zero])
  simp only [ite_true] at h1
  have i1 (i : V) : Integrable (fun t => flow J ℓ r d e ρ i t * F' i t) (angles V) :=
    integrable_angles ((continuous_flow i).continuousOn.mul (hF.continuous_deriv i))
  have i2 (i : V) : Integrable (fun t => F t * flowSlope J ℓ r d e ρ i t) (angles V) :=
    integrable_angles (hF.continuous.mul (continuous_flowSlope i).continuousOn)
  have h2 (i : V) : ∫ t, flow J ℓ r d e ρ i t * F' i t ∂angles V =
      -∫ t, F t * flowSlope J ℓ r d e ρ i t ∂angles V := by
    have h3 := integral_add (i1 i) (i2 i)
    have h4 : (fun t => flow J ℓ r d e ρ i t * F' i t + F t * flowSlope J ℓ r d e ρ i t) =
        fun t => F' i t * flow J ℓ r d e ρ i t + F t * flowSlope J ℓ r d e ρ i t :=
      funext fun t => by ring
    simp only [h4, h1 i] at h3
    linarith only [h3]
  rw [integral_finsetSum _ fun i _ => i1 i]
  simp only [h2]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => i2 i, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only
  rw [← Finset.mul_sum, sum_flowSlope hJ, ← mul_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

/-- The divergence identity (2) with the marked kernels. -/
theorem transport (hJ : ∀ x y, J x y = J y x) {F : (V → ℝ) → ℝ} {F' : V → (V → ℝ) → ℝ}
    (hF : Smooth F F') :
    ∫ t, (∑ i, reading J ℓ d (first ρ t) i * reading J r e (second ρ t) i * F' i t) *
        angleWeight J ℓ r ρ t ∂angles V =
      ∫ t, F t * (∑ i, ∑ j, d i * (kernel J r (second ρ t) i j - kernel J ℓ (first ρ t) i j) * e j) *
        angleWeight J ℓ r ρ t ∂angles V := by
  have h := integral_flow (ℓ := ℓ) (r := r) (d := d) (e := e) (ρ := ρ) hJ hF
  refine Eq.trans ?_ (h.trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [Finset.sum_mul, flow, reading, angleWeight]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := (mass_pos (J := J) (ℓ := ℓ) (first ρ t)).ne'
    have h2 := (mass_pos (J := J) (ℓ := r) (second ρ t)).ne'
    field_simp
  · refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    have h1 := (mass_pos (J := J) (ℓ := ℓ) (first ρ t)).ne'
    have h2 := (mass_pos (J := J) (ℓ := r) (second ρ t)).ne'
    have e1 : ∑ i, ∑ j, d i * (kernel J r (second ρ t) i j - kernel J ℓ (first ρ t) i j) * e j =
        ∑ i, (d i * (second ρ t i * reading J r e (second ρ t) i) -
          first ρ t i * reading J ℓ d (first ρ t) i * e i) := by
      have q1 (i : V) := sum_kernel (J := J) (ℓ := r) e (second ρ t) i
      have q2 (i : V) := sum_kernel (J := J) (ℓ := ℓ) d (first ρ t) i
      have q3 : ∑ i, ∑ j, d i * kernel J ℓ (first ρ t) i j * e j =
          ∑ i, first ρ t i * reading J ℓ d (first ρ t) i * e i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← q2, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [kernel_symm hJ _ i j]; ring
      rw [Finset.sum_sub_distrib, ← q3, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← q1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [reading, angleWeight]
    field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
