module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Remainder.Smooth
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Statement
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Torus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Limit

/-! The sine of the double labels under two far legs of equal sign, arrival/remote.md (4):
the two far legs have a nonnegative mean against every nondecreasing function of the
double labels, for every boundary state. The remainder costs one sixth of the third moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open MeasureTheory Filter
open scoped NNReal ComplexConjugate Topology
open Duration (Window window)
open Duration.Cut (spinEnergy continuous_spinEnergy energy_joined radius radius_nonneg drift
  torusGraph torus_integral)
open QuantumFieldTheory.SpinField.Critical.Charge
open QuantumFieldTheory.SpinField.NonGaussian

variable {N : ℕ+} {i j : Fin N}

/-- Two labels of equal sign against a nondecreasing function of the double labels on a
finite ferromagnetic graph. -/
theorem graph_nonneg {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
    (hij : i ≠ j) (a : I → ℝ≥0) (v w : I) {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x)
    (hc : Continuous h') (h0 : ∀ x, 0 ≤ h' x) :
    0 ≤ ∫ σ : I → Spin N, (coord i j (σ v) * coord i j (σ w)).re *
      h (2 * ∑ x, (a x : ℝ) * (coord i j (σ x) ^ 2).re) * Real.exp (spinEnergy g σ)
        ∂spinProduct N I := by
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hs (x : I) : Continuous fun σ : I → Spin N => coord i j (σ x) :=
    (continuous_coord i j).comp (continuous_apply x)
  have hF : Continuous fun σ : I → Spin N => (coord i j (σ v) * coord i j (σ w)).re *
      h (2 * ∑ x, (a x : ℝ) * (coord i j (σ x) ^ 2).re) * Real.exp (spinEnergy g σ) :=
    ((Complex.continuous_re.comp ((hs v).mul (hs w))).mul (hh.comp (continuous_const.mul
      (continuous_finsetSum _ fun x _ => continuous_const.mul
        (Complex.continuous_re.comp ((hs x).pow 2)))))).mul
          (Real.continuous_exp.comp (continuous_spinEnergy g))
  rw [integral_joined I hij hF]
  refine integral_nonneg fun u => ?_
  have hz (z : I → Circle) (x : I) : coord i j (joined I hij (u, z) x) =
      Remainder.place (radius u) z x := coord_joinSpin hij (u x) (z x)
  have hq (z : I → Circle) (x : I) : (Remainder.place (radius u) z x ^ 2).re =
      radius u x * ((z x : ℂ) ^ 2).re := by
    rw [Remainder.place, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (radius_nonneg u x),
      Complex.re_ofReal_mul]
  have he (z : I → Circle) : (coord i j (joined I hij (u, z) v) *
      coord i j (joined I hij (u, z) w)).re *
        h (2 * ∑ x, (a x : ℝ) * (coord i j (joined I hij (u, z) x) ^ 2).re) *
          Real.exp (spinEnergy g (joined I hij (u, z))) =
      Real.exp (drift g fun x => (u x).val) * (Remainder.legs (radius u) v w z *
        h (Remainder.double a (radius u) z) * Remainder.weigh g (radius u) z) := by
    simp only [hz, hq, energy_joined, Remainder.legs, Remainder.double]
    ring
  change 0 ≤ ∫ z, _ ∂XY.product I
  simp only [he]
  rw [integral_const_mul]
  exact mul_nonneg (Real.exp_pos _).le
    (Remainder.pairing_nonneg g (radius_nonneg u) v w hd hc h0)

theorem continuous_twin (i j : Fin N) (B : Finset Site) (v : Site → ℝ) :
    Continuous (twin i j B v) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul (Complex.continuous_re.comp
    (((continuous_coord i j).comp (continuous_apply x)).pow 2))

theorem continuous_far (i j : Fin N) (w w' : Window) : Continuous (far i j w w') :=
  Complex.continuous_re.comp ((Duration.continuous_window i j w).mul
    (Duration.continuous_window i j w'))

/-- The same positivity for two sites of a boundary state. -/
theorem site_nonneg {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hν : Threshold.BoundaryState β ν) (hij : i ≠ j) (B : Finset Site) {v : Site → ℝ}
    (hv : ∀ x, 0 ≤ v x) (x y : Site) {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x)
    (hc : Continuous h') (h0 : ∀ x, 0 ≤ h' x) :
    0 ≤ ∫ σ, (coord i j (σ x) * coord i j (σ y)).re * h (2 * twin i j B v σ) ∂ν.toMeasure := by
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hs (x : Site) : Continuous fun σ : SpinConfiguration N => coord i j (σ x) :=
    (continuous_coord i j).comp (continuous_apply x)
  have hF : Continuous fun σ : SpinConfiguration N =>
      (coord i j (σ x) * coord i j (σ y)).re * h (2 * twin i j B v σ) :=
    (Complex.continuous_re.comp ((hs x).mul (hs y))).mul
      (hh.comp (continuous_const.mul (continuous_twin i j B v)))
  refine ge_of_tendsto (Duration.tendsto_observe hν hF) (Eventually.of_forall fun k => ?_)
  let p := dyadicProjection k
  let a (t : DyadicTorus k) : ℝ≥0 := ∑ x ∈ B, if p x = t then (v x).toNNReal else 0
  have ha (η : PeriodicConfig N (DyadicTorus k)) : twin i j B v (extendPeriod p η) =
      ∑ t, (a t : ℝ) * (coord i j (η t) ^ 2).re := by
    have h1 (t : DyadicTorus k) : (a t : ℝ) * (coord i j (η t) ^ 2).re =
        ∑ x ∈ B, if p x = t then v x * (coord i j (η (p x)) ^ 2).re else 0 := by
      rw [NNReal.coe_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with ht
      · rw [Real.coe_toNNReal _ (hv x), ht]
      · rw [NNReal.coe_zero, zero_mul]
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    rfl
  rw [torus_integral hν.pos.le p hF]
  refine div_nonneg ?_ (torusPartition_pos N β p).le
  have hg := graph_nonneg (torusGraph hν.pos.le p) hij a (p x) (p y) hd hc h0
  simp only [← ha] at hg
  exact hg

/-- Two far windows against a nondecreasing function of the double labels. -/
theorem far_nonneg {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hν : Threshold.BoundaryState β ν) (hij : i ≠ j) (B : Finset Site) {v : Site → ℝ}
    (hv : ∀ x, 0 ≤ v x) {w w' : Window} (hw : 0 ≤ w) (hw' : 0 ≤ w') {h h' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt h (h' x) x) (hc : Continuous h') (h0 : ∀ x, 0 ≤ h' x) :
    0 ≤ ∫ σ, far i j w w' σ * h (2 * twin i j B v σ) ∂ν.toMeasure := by
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hs (x : Site) : Continuous fun σ : SpinConfiguration N => coord i j (σ x) :=
    (continuous_coord i j).comp (continuous_apply x)
  have hi (x y : Site) : Integrable (fun σ : SpinConfiguration N => w x * w' y *
      ((coord i j (σ x) * coord i j (σ y)).re * h (2 * twin i j B v σ))) ν.toMeasure :=
    (continuous_const.mul ((Complex.continuous_re.comp ((hs x).mul (hs y))).mul
      (hh.comp (continuous_const.mul (continuous_twin i j B v))))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have he (σ : SpinConfiguration N) : far i j w w' σ * h (2 * twin i j B v σ) =
      ∑ x ∈ w.support, ∑ y ∈ w'.support, w x * w' y *
        ((coord i j (σ x) * coord i j (σ y)).re * h (2 * twin i j B v σ)) := by
    rw [far, window, window, Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum, Complex.re_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.re_ofReal_mul, mul_assoc]
  simp only [he]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_nonneg fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_nonneg fun y _ => ?_
  rw [integral_const_mul]
  exact mul_nonneg (mul_nonneg (hw x) (hw' y)) (site_nonneg hν hij B hv x y hd hc h0)

/-- The sine of the double labels differs from them by one sixth of the third moment. -/
theorem remainder {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hν : Threshold.BoundaryState β ν) (hij : i ≠ j) : Remainder i j ν := by
  refine ⟨1 / 6, by norm_num, fun B v w w' t hv hw hw' => ?_⟩
  let s := t / 2
  have hcos (x : ℝ) : 0 ≤ 1 - Real.cos (s * x) ∧ 1 - Real.cos (s * x) ≤ (s * x) ^ 2 / 2 :=
    ⟨sub_nonneg.mpr (Real.cos_le_one _),
      by linarith [Real.one_sub_sq_div_two_le_cos (x := s * x)]⟩
  have hbase (x : ℝ) : HasDerivAt (fun x => s * x - Real.sin (s * x))
      (s * (1 - Real.cos (s * x))) x := by
    have h1 : HasDerivAt (fun x => s * x) s x := by simpa using (hasDerivAt_id x).const_mul s
    refine (h1.sub h1.sin).congr_deriv ?_
    ring
  have hcube (x : ℝ) : HasDerivAt (fun x => |s| ^ 3 * x ^ 3 / 6) (|s| ^ 3 * x ^ 2 / 2) x := by
    refine (((hasDerivAt_pow 3 x).const_mul (|s| ^ 3)).div_const 6).congr_deriv ?_
    push_cast
    ring
  have hsize (x : ℝ) : |s * (1 - Real.cos (s * x))| ≤ |s| ^ 3 * x ^ 2 / 2 := by
    rw [abs_mul, abs_of_nonneg (hcos x).1]
    refine (mul_le_mul_of_nonneg_left (hcos x).2 (abs_nonneg s)).trans_eq ?_
    rw [mul_pow, ← sq_abs s]
    ring
  have hc : Continuous fun x : ℝ => s * (1 - Real.cos (s * x)) := by fun_prop
  have hc' : Continuous fun x : ℝ => |s| ^ 3 * x ^ 2 / 2 := by fun_prop
  have h1 := far_nonneg hν hij B hv hw hw' (fun x => (hcube x).add (hbase x)) (hc'.add hc)
    fun x => by have := (abs_le.mp (hsize x)).1; linarith
  have h2 := far_nonneg hν hij B hv hw hw' (fun x => (hcube x).sub (hbase x)) (hc'.sub hc)
    fun x => by have := (abs_le.mp (hsize x)).2; linarith
  have hD := continuous_twin i j B v
  have hf := continuous_far i j w w'
  let X (σ : SpinConfiguration N) : ℝ := twin i j B v σ ^ 3 * far i j w w' σ
  let Y (σ : SpinConfiguration N) : ℝ :=
    (t * twin i j B v σ - Real.sin (t * twin i j B v σ)) * far i j w w' σ
  have hX : Integrable X ν.toMeasure :=
    ((hD.pow 3).mul hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hY : Integrable Y ν.toMeasure := (((continuous_const.mul hD).sub (Real.continuous_sin.comp
    (continuous_const.mul hD))).mul hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hst (x : ℝ) : s * (2 * x) = t * x := by simp only [s]; ring
  have hs3 (x : ℝ) : |s| ^ 3 * (2 * x) ^ 3 = |t| ^ 3 * x ^ 3 := by
    simp only [s, abs_div, abs_two]
    ring
  have e1 (σ : SpinConfiguration N) : far i j w w' σ * (|s| ^ 3 * (2 * twin i j B v σ) ^ 3 / 6 +
      (s * (2 * twin i j B v σ) - Real.sin (s * (2 * twin i j B v σ)))) =
      |t| ^ 3 / 6 * X σ + Y σ := by
    rw [hst, hs3]
    simp only [X, Y]
    ring
  have e2 (σ : SpinConfiguration N) : far i j w w' σ * (|s| ^ 3 * (2 * twin i j B v σ) ^ 3 / 6 -
      (s * (2 * twin i j B v σ) - Real.sin (s * (2 * twin i j B v σ)))) =
      |t| ^ 3 / 6 * X σ - Y σ := by
    rw [hst, hs3]
    simp only [X, Y]
    ring
  simp only [Pi.add_apply, e1] at h1
  simp only [Pi.sub_apply, e2] at h2
  rw [integral_add (hX.const_mul _) hY, integral_const_mul] at h1
  rw [integral_sub (hX.const_mul _) hY, integral_const_mul] at h2
  change |∫ σ, Y σ ∂ν.toMeasure| ≤ 1 / 6 * |t| ^ 3 * ∫ σ, X σ ∂ν.toMeasure
  rw [abs_le]
  constructor <;> linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
