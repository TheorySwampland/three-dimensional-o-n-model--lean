module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Table

/-! A table of labels vanishes unless the two signs are equally numerous.
Tables are read from the null directions of the cone, up to a sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

open MeasureTheory
open StatisticalMechanics.LeeYang (mean prior beam causal signal causal_beam Axis signal_add
  signal_smul signal_beam phase continuous_signal)
open LayerBridge.Capacity (exchange continuous_exchange mean_add mean_const_mul mean_neg)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (tags continuous_tags)
open FixedCenter.Large.Charge
open scoped ComplexConjugate InnerProductSpace

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {P M : Multiset (I → ℝ)}

/-- The same rotation at every site. -/
def rotateAll (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (σ : I → Spin N) : I → Spin N :=
  fun x => rotateSpin U (σ x)

theorem mean_rotateAll (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) {F : (I → Spin N) → ℝ}
    (hF : Continuous F) :
    mean (exchange u v J) (fun σ => F (rotateAll U σ)) = mean (exchange u v J) F := by
  have hp : MeasurePreserving (rotateAll (I := I) U) (prior I N) (prior I N) :=
    measurePreserving_pi _ _ (f := fun _ => rotateSpin U) fun _ => rotateSpin_measurePreserving U
  have hc : Continuous fun σ => F σ * Real.exp (exchange u v J σ) :=
    hF.mul (Real.continuous_exp.comp (continuous_exchange (u := u) (v := v) (J := J) N))
  have h := integral_map (μ := prior I N) hp.measurable.aemeasurable
    (f := fun σ => F σ * Real.exp (exchange u v J σ)) hc.aestronglyMeasurable
  rw [hp.map_eq] at h
  have he (σ : I → Spin N) : exchange u v J (rotateAll U σ) = exchange u v J σ :=
    Finset.sum_congr rfl fun e _ => congrArg (J e * ·) (U.inner_map_map _ _)
  simp only [mean]
  rw [h]
  simp only [he]

theorem value_rotate (hij : i ≠ j) (t : ℝ) (f : I → ℝ) (σ : I → Spin N) :
    value i j f (rotateAll (((plane hij).single i).turn.rotation t) σ) =
      Complex.exp (t * Complex.I) * value i j f σ := by
  rw [value, value, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h (τ : I → Spin N) : coord i j (τ x) = (plane hij).coordinate i (τ x).val :=
    (generator_coord hij x τ).symm
  have hr := (plane hij).coordinate_single (c := i) (by simp [plane]) t (σ x).val i
  rw [Pairing.phase, ite_eq_left rfl] at hr
  rw [h, h, mul_left_comm]
  exact congrArg _ hr

theorem labels_rotate (hij : i ≠ j) (t : ℝ) (P M : Multiset (I → ℝ)) (σ : I → Spin N) :
    labels i j P M (rotateAll (((plane hij).single i).turn.rotation t) σ) =
      Complex.exp ((((P.card : ℝ) - M.card) * t : ℝ) * Complex.I) * labels i j P M σ := by
  have he : conj (Complex.exp (t * Complex.I)) = Complex.exp (-(t * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  simp only [labels, value_rotate, map_mul, he, Multiset.prod_map_mul, Multiset.map_const',
    Multiset.prod_replicate, ← Complex.exp_natCast_mul]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem mean_labels_zero (hij : i ≠ j) (h : P.card ≠ M.card) (c : ℂ) :
    mean (exchange u v J) (fun σ => (c * labels i j P M σ).re) = 0 := by
  have hd : (P.card : ℝ) - M.card ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne h)
  have hm := mean_rotateAll (u := u) (v := v) (J := J)
    (((plane hij).single i).turn.rotation (Real.pi / ((P.card : ℝ) - M.card)))
    (F := fun σ => (c * labels i j P M σ).re)
    (Complex.continuous_re.comp (continuous_const.mul (continuous_labels i j P M)))
  have he : Complex.exp ((((P.card : ℝ) - M.card) * (Real.pi / ((P.card : ℝ) - M.card)) : ℝ) *
      Complex.I) = -1 := by
    rw [mul_div_cancel₀ _ hd, Complex.exp_pi_mul_I]
  simp only [labels_rotate, he, neg_one_mul, mul_neg, Complex.neg_re, mean_neg] at hm
  linarith only [hm]

theorem table_zero (hij : i ≠ j) (h : P.card ≠ M.card) : table u v J i j P M = 0 := by
  have := mean_labels_zero (u := u) (v := v) (J := J) hij h 1
  simp only [one_mul] at this
  exact this

/-- The null direction which reads a window with the sign `s`. -/
def ray (i j : Fin N) (s : ℝ) (f : I → ℝ) : Axis I N → ℝ := beam f i + s • beam f j

omit [Fintype I] in
theorem ray_causal (hij : i ≠ j) {f : I → ℝ} (hf : 0 ≤ f) {s : ℝ} (hs : |s| ≤ 1) :
    ray i j s f ∈ causal I i := causal_beam hf hij hs

theorem signal_plus (hij : i ≠ j) (f : I → ℝ) (σ : I → Spin N) :
    signal i (ray i j 1 f) σ = -Complex.I * value i j f σ := by
  rw [ray, signal_add, signal_smul, signal_beam, signal_beam, phase, ite_eq_left rfl, phase,
    ite_eq_right hij.symm, value, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coord, Complex.ofReal_one]
  linear_combination ((f x : ℂ) * (σ x).val j) * Complex.I_sq

theorem signal_minus (hij : i ≠ j) (f : I → ℝ) (σ : I → Spin N) :
    signal i (ray i j (-1) f) σ = -Complex.I * conj (value i j f σ) := by
  rw [ray, signal_add, signal_smul, signal_beam, signal_beam, phase, ite_eq_left rfl, phase,
    ite_eq_right hij.symm, value, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coord, map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_one]
  linear_combination (-(f x : ℂ) * (σ x).val j) * Complex.I_sq

/-- The directions of a table. -/
def rays (i j : Fin N) (P M : List (I → ℝ)) : List (Axis I N → ℝ) :=
  P.map (ray i j 1) ++ M.map (ray i j (-1))

omit [Fintype I] in
theorem rays_causal (hij : i ≠ j) {P M : List (I → ℝ)} (hP : ∀ f ∈ P, 0 ≤ f)
    (hM : ∀ f ∈ M, 0 ≤ f) : ∀ w ∈ rays i j P M, w ∈ causal I i := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
    exact ray_causal hij (hP f hf) (by simp)
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
    exact ray_causal hij (hM f hf) (by simp)

theorem tags_rays (hij : i ≠ j) (P M : List (I → ℝ)) (σ : I → Spin N) :
    tags i (rays i j P M) σ = (-Complex.I) ^ (P.length + M.length) * labels i j P M σ := by
  have h (S : List (I → ℝ)) (s : ℝ) (F : (I → ℝ) → ℂ)
      (hs : ∀ f, signal i (ray i j s f) σ = -Complex.I * F f) :
      ((S.map (ray i j s)).map fun w => signal i w σ).prod =
        (-Complex.I) ^ S.length * (S.map F).prod := by
    induction S with
    | nil => simp
    | cons a S ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, ih, hs, List.map_cons, List.prod_cons,
        List.length_cons, pow_succ]
      ring
  rw [tags, rays, List.map_append, List.prod_append, h P 1 _ fun f => signal_plus hij f σ,
    h M (-1) _ fun f => signal_minus hij f σ, labels, Multiset.map_coe, Multiset.map_coe,
    Multiset.prod_coe, Multiset.prod_coe, pow_add]
  ring

/-- The reading of a table in the null directions. -/
theorem mean_tags (hij : i ≠ j) (P M : List (I → ℝ)) :
    mean (exchange u v J) (fun σ => (tags i (rays i j P M) σ).re) =
      (-1) ^ M.length * table u v J i j P M := by
  simp only [tags_rays hij]
  by_cases h : P.length = M.length
  · have he : (-Complex.I) ^ (P.length + M.length) = (((-1) ^ M.length : ℝ) : ℂ) := by
      rw [h, ← two_mul, pow_mul, neg_sq, Complex.I_sq]
      push_cast
      rfl
    simp only [he, Complex.re_ofReal_mul, mean_const_mul]
    rfl
  · have h' : (P : Multiset (I → ℝ)).card ≠ (M : Multiset (I → ℝ)).card := h
    rw [table_zero hij h', mul_zero]
    exact mean_labels_zero hij h' _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end
