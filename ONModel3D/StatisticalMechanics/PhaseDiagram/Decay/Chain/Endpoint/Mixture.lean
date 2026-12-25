module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Averaged
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Staged

/-! The Cauchy inequality between one mark and a mixture of marks, averaged over the position
of the first mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {q₀ b x : Space} {κ δ : ℝ} {n R : ℕ} {p : Fin n → ℝ}

/-- The Cauchy inequality in the form of integrals. -/
theorem split_cauchy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A B D : Ω → ℝ}
    (hA : Integrable A P) (hB : Integrable B P) (hD : Integrable D P) (hA0 : ∀ᵐ w ∂P, 0 ≤ A w)
    (hB0 : ∀ᵐ w ∂P, 0 ≤ B w) (h : ∀ᵐ w ∂P, D w ^ 2 ≤ A w * B w) :
    (∫ w, D w ∂P) ^ 2 ≤ (∫ w, A w ∂P) * ∫ w, B w ∂P := by
  have h1 (t : ℝ) : 0 ≤ (∫ w, A w ∂P) * (t * t) + (-2 * ∫ w, D w ∂P) * t + ∫ w, B w ∂P := by
    have h2 : 0 ≤ ∫ w, (A w * (t * t) + (-2 * t) * D w + B w) ∂P := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hA0,hB0,h] with w a0 b0 h3
      change 0 ≤ A w * (t * t) + (-2 * t) * D w + B w
      have h4 : (2 * t * D w) ^ 2 ≤ (A w * (t * t) + B w) ^ 2 := by
        nlinarith [sq_nonneg (A w * (t * t) - B w),mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h3)]
      have h5 := abs_le_of_sq_le_sq h4 (add_nonneg (mul_nonneg a0 (mul_self_nonneg t)) b0)
      linarith [(abs_le.mp h5).2]
    have h3 : Integrable (fun w => A w * (t * t) + (-2 * t) * D w) P :=
      (hA.mul_const _).add (hD.const_mul _)
    rw [integral_add h3 hB,integral_add (hA.mul_const _) (hD.const_mul _),integral_mul_const,
      integral_const_mul] at h2
    linarith
  have h2 := discrim_le_zero h1
  rw [discrim] at h2
  linarith

theorem mass_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) (a b x : Space) :
    0 ≤ mass i j ν R a b x := by
  have hb := Growth.double_pos h hij R
  have hg := Growth.axial_pos h hij R
  have ht : 0 ≤ Growth.triple i j ν (corner R x) (corner R a) (corner R b) :=
    (Growth.profile h hij).triple_nonneg _ _ _
  unfold mass
  positivity

theorem cost_nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) (a b x y z : Space) :
    0 ≤ cost i j ν R a b x y z := by
  have hb := Growth.double_pos h hij R
  have hg := Growth.axial_pos h hij R
  have ht (P M : Multiset Site) := Growth.Chain.table_nonneg hij h P M
  rw [cost,third]
  exact div_nonneg (div_nonneg (add_nonneg (add_nonneg (ht _ _) (ht _ _)) (ht _ _)) (by norm_num))
    (by positivity)

/-- The inner average of a bounded kernel with the weight of the leg. -/
theorem inner_average (hS : Steps q₀ b κ δ) (l : ℕ) {U : Space × Space → ℝ} (hU : Measurable U)
    {B : ℝ} (hB : ∀ w, |U w| ≤ B) :
    (Measurable fun y => ∫ z, ‖z‖ * U (y,z) ∂shellLaw q₀ κ δ l) ∧
      ∀ y, |∫ z, ‖z‖ * U (y,z) ∂shellLaw q₀ κ δ l| ≤ 2 * ‖q₀‖ * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0,0))
  refine ⟨?_,fun y => ?_⟩
  · have h3 : StronglyMeasurable fun w : Space × Space => ‖w.2‖ * U (w.1,w.2) :=
      (measurable_snd.norm.mul hU).stronglyMeasurable
    exact (h3.integral_prod_right (ν := shellLaw q₀ κ δ l)).measurable
  · have h3 := norm_integral_le_of_norm_le_const (μ := shellLaw q₀ κ δ l) (C := 2 * ‖q₀‖ * B)
      (f := fun z => ‖z‖ * U (y,z)) ((shell_bound hS l).mono fun z hz => by
        rw [norm_mul,norm_norm]
        exact mul_le_mul hz (hB _) (norm_nonneg _) (by positivity))
    simpa using h3

/-- A double integral against the mixture. -/
theorem mixed_double (hS : Steps q₀ b κ δ) (hp : ∀ k, 0 ≤ p k) {U : Space × Space → ℝ}
    (hU : Measurable U) {B : ℝ} (hB : ∀ w, |U w| ≤ B) :
    ∫ y, mixed q₀ κ δ p y * ∫ z, mixed q₀ κ δ p z * U (y,z) = ∑ k : Fin n, p k * ∑ l : Fin n, p l *
      ∫ y, ‖y‖ * ∫ z, ‖z‖ * U (y,z) ∂shellLaw q₀ κ δ l ∂shellLaw q₀ κ δ k := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0,0))
  have hin (l : Fin n) := inner_average hS l hU hB
  let I (y : Space) : ℝ := ∑ l : Fin n, p l * ∫ z, ‖z‖ * U (y,z) ∂shellLaw q₀ κ δ l
  have e1 (y : Space) : ∫ z, mixed q₀ κ δ p z * U (y,z) = I y :=
    mixed_integral hS p (hU.comp (measurable_const.prodMk measurable_id)) fun z => hB (y,z)
  have mI : Measurable I := Finset.measurable_sum _ fun l _ => (hin l).1.const_mul _
  have bI (y : Space) : |I y| ≤ ∑ l, p l * (2 * ‖q₀‖ * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul,abs_of_nonneg (hp l)]
    exact mul_le_mul_of_nonneg_left ((hin l).2 y) (hp l)
  simp only [e1]
  rw [mixed_integral hS p mI bI]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  simp only [I,Finset.mul_sum]
  have h4 (l : Fin n) : Integrable (fun y => ‖y‖ * (p l * ∫ z, ‖z‖ * U (y,z) ∂shellLaw q₀ κ δ l))
      (shellLaw q₀ κ δ k) := by
    refine .of_bound (measurable_norm.mul ((hin l).1.const_mul (p l))).aestronglyMeasurable
      (2 * ‖q₀‖ * (p l * (2 * ‖q₀‖ * B))) ((shell_bound hS k).mono fun y hy => ?_)
    rw [norm_mul,norm_norm,norm_mul,Real.norm_of_nonneg (hp l)]
    exact mul_le_mul hy (mul_le_mul_of_nonneg_left ((hin l).2 y) (hp l))
      (mul_nonneg (hp l) (norm_nonneg _)) (by positivity)
  rw [integral_finsetSum _ fun l _ => h4 l]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by ring)

/-- The minimum with the first moment may be dropped. -/
theorem mixed_drop (hS : Steps q₀ b κ δ) (hp : ∀ k, 0 ≤ p k) {U : Space × Space → ℝ}
    (hU : Measurable U) {B t : ℝ} (hB : ∀ w, |U w| ≤ B) (h0 : ∀ w, 0 ≤ U w) (ht : 0 ≤ t) :
    ∫ y, mixed q₀ κ δ p y * ∫ z, mixed q₀ κ δ p z * min t (U (y,z)) ≤
      ∫ y, mixed q₀ κ δ p y * ∫ z, mixed q₀ κ δ p z * U (y,z) := by
  have hi := mixed_integrable (n := n) hS p
  have hn := mixed_nonneg (n := n) hS hp
  have hin (l : Fin n) := inner_average hS l hU hB
  have e1 (y : Space) : ∫ z, mixed q₀ κ δ p z * U (y,z) =
      ∑ l : Fin n, p l * ∫ z, ‖z‖ * U (y,z) ∂shellLaw q₀ κ δ l :=
    mixed_integral hS p (hU.comp (measurable_const.prodMk measurable_id)) fun z => hB (y,z)
  have mI : Measurable fun y => ∫ z, mixed q₀ κ δ p z * U (y,z) := by
    simp only [e1]
    exact Finset.measurable_sum _ fun l _ => (hin l).1.const_mul _
  have bI (y : Space) : |∫ z, mixed q₀ κ δ p z * U (y,z)| ≤ ∑ l, p l * (2 * ‖q₀‖ * B) := by
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul,abs_of_nonneg (hp l)]
    exact mul_le_mul_of_nonneg_left ((hin l).2 y) (hp l)
  have k1 (y z : Space) : 0 ≤ mixed q₀ κ δ p z * min t (U (y,z)) :=
    mul_nonneg (hn z) (le_min ht (h0 _))
  have k2 (y : Space) : ∫ z, mixed q₀ κ δ p z * min t (U (y,z)) ≤ ∫ z, mixed q₀ κ δ p z * U (y,z) :=
    integral_mono_of_nonneg (.of_forall (k1 y)) (hi.mul_bdd (c := B)
      (hU.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (.of_forall fun z => hB (y,z))) (.of_forall fun z =>
          mul_le_mul_of_nonneg_left (min_le_right _ _) (hn z))
  exact integral_mono_of_nonneg (.of_forall fun y => mul_nonneg (hn y) (integral_nonneg (k1 y)))
    (hi.mul_bdd (c := ∑ l, p l * (2 * ‖q₀‖ * B)) mI.aestronglyMeasurable (.of_forall fun y => bI y))
    (.of_forall fun y => mul_le_mul_of_nonneg_left (k2 y) (hn y))

theorem measurable_swing_right (R : ℕ) (a b x : Space) : Measurable fun y => swing i j ν R a b x y := by
  have h1 : (fun y => swing i j ν R a b x y) = (fun s : Site => turn i j ν (corner R a) (corner R b)
      (corner R x) s / (double i j ν R ^ 2 * axial i j ν R)) ∘ corner R := rfl
  rw [h1]
  exact (measurable_of_countable _).comp (Tensor.measurable_corner R)

theorem measurable_cost_right (R : ℕ) (a b x : Space) :
    Measurable fun w : Space × Space => cost i j ν R a b x w.1 w.2 := by
  have h1 : (fun w : Space × Space => cost i j ν R a b x w.1 w.2) =
      (fun s : Site × Site => third i j ν (corner R a) (corner R b) (corner R x) s.1 s.2 /
        (double i j ν R ^ 3 * axial i j ν R)) ∘ fun w => (corner R w.1,corner R w.2) := rfl
  rw [h1]
  exact (measurable_of_countable _).comp (((Tensor.measurable_corner R).comp measurable_fst).prodMk
    ((Tensor.measurable_corner R).comp measurable_snd))

/-- The Cauchy inequality for a fixed first mark. -/
theorem mixed_cauchy (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hS : Steps q₀ b κ δ)
    (hp : ∀ k, 0 ≤ p k) (hR : 1 ≤ R) (x : Space) :
    (∑ k : Fin n, p k * ∫ y, ‖y‖ * (|swing i j ν R 0 b x y| / 4) ∂shellLaw q₀ κ δ k) ^ 2 ≤
      mass i j ν R 0 b x * ∑ k : Fin n, p k * ∑ l : Fin n, p l *
        ∫ y, ‖y‖ * ∫ z, ‖z‖ * cost i j ν R 0 b x y z ∂shellLaw q₀ κ δ l ∂shellLaw q₀ κ δ k := by
  obtain ⟨B,hB,hm⟩ := moment_bound h hij R
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hb := Growth.double_pos h hij R
  have hbox : ∀ y, mixed q₀ κ δ p y ≠ 0 → corner R y ∈ box (⌈(2 * ‖q₀‖ + 2) * R⌉₊) := fun y hy => by
    refine mem_box ((norm_site_le hR _).trans (le_trans ?_ (Nat.le_ceil _)))
    refine mul_le_mul_of_nonneg_right ?_ hR'.le
    have h1 := node_norm hR y
    have h2 : 2 / (R:ℝ) ≤ 2 := div_le_self two_pos.le (by exact_mod_cast hR)
    have h3 := mixed_support hS hy
    change ‖node R y‖ ≤ _
    linarith
  have m1 : Measurable fun y => |swing i j ν R 0 b x y| / 4 :=
    (measurable_swing_right R 0 b x).abs.div_const _
  have m2 : Measurable fun w : Space × Space => cost i j ν R 0 b x w.1 w.2 :=
    measurable_cost_right R 0 b x
  have h1 := cell_cauchy h hij (mixed_nonneg hS hp) (mixed_integrable (n := n) hS p) hbox 0 b x
  have h2 : ∀ y, |(|swing i j ν R 0 b x y| / 4)| ≤ B := fun y => by
    rw [abs_div,abs_abs,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans (hm 0 b x y 0).2.1
  rw [mixed_integral hS p m1 h2] at h1
  have hmass := mass_nonneg h hij R 0 b x
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hmass)
  let U : Space × Space → ℝ := fun w => cost i j ν R 0 b x w.1 w.2
  have hU : ∀ w, |U w| ≤ B := fun w => (hm 0 b x w.1 w.2).2.2
  have e1 := mixed_double (n := n) hS hp (U := U) m2 hU
  have e2 := mixed_drop (n := n) hS hp (U := U) m2 hU (fun w => cost_nonneg h hij R 0 b x _ _)
    (t := mass i j ν R 0 b x / double i j ν R ^ 2) (div_nonneg hmass (sq_nonneg _))
  exact e2.trans_eq e1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
