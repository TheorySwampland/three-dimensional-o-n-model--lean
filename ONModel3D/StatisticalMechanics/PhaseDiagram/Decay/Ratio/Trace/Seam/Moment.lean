module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Balance
public import ONModel3D.StatisticalMechanics.LeeYang.ExpIntegral

/-! Moments of windowed labels for an energy which is invariant under the common
rotation of the plane of the labels, plateau/seamfield.md. Fields and penalties in the
other coordinates are allowed. A reading at a signed negative source selects one moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam

open MeasureTheory Product
open StatisticalMechanics.LeeYang (mean prior partition signal beam phase signal_add signal_smul
  signal_beam continuous_signal hasSum_exp_integral)
open LayerBridge.Capacity (mean_const_mul mean_add)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (reading factors)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (tags continuous_tags)
open FixedCenter.Large.Charge
open scoped ComplexConjugate

variable {I : Type*} [Fintype I] {N : ℕ+} {i j : Fin N} {H : (I → Spin N) → ℝ}

/-- An energy which is invariant under the common rotation of the plane. -/
structure IsTurned (hij : i ≠ j) (H : (I → Spin N) → ℝ) : Prop where
  continuous : Continuous H
  turn : ∀ (t : ℝ) (σ : I → Spin N),
    H (rotateAll (((plane hij).single i).turn.rotation t) σ) = H σ

/-- The mean of a product of labels. -/
def moment (i j : Fin N) (H : (I → Spin N) → ℝ) (P M : Multiset (I → ℝ)) : ℝ :=
  mean H fun σ => (labels i j P M σ).re

theorem moment_symm (P M : Multiset (I → ℝ)) : moment i j H P M = moment i j H M P := by
  refine congrArg (mean _) (funext fun σ => ?_)
  rw [← Complex.conj_re (labels i j M P σ), labels, labels, map_mul, map_multiset_prod,
    map_multiset_prod, Multiset.map_map, Multiset.map_map, mul_comm]
  simp only [Function.comp_def, Complex.conj_conj]

theorem labels_cons (f : I → ℝ) (P M : Multiset (I → ℝ)) (σ : I → Spin N) :
    labels i j (f ::ₘ P) M σ = value i j f σ * labels i j P M σ := by
  rw [labels, labels, Multiset.map_cons, Multiset.prod_cons, mul_assoc]

theorem moment_add (hH : Continuous H) (f g : I → ℝ) (P M : Multiset (I → ℝ)) :
    moment i j H ((f + g) ::ₘ P) M = moment i j H (f ::ₘ P) M + moment i j H (g ::ₘ P) M := by
  have hc (Q : Multiset (I → ℝ)) : Continuous fun σ => (labels i j Q M σ).re :=
    Complex.continuous_re.comp (continuous_labels i j _ _)
  rw [moment, moment, moment, ← mean_add _ (hc _) (hc _) hH]
  refine congrArg (mean _) (funext fun σ => ?_)
  have hv : value i j (f + g) σ = value i j f σ + value i j g σ := by
    simp only [value, Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  rw [labels_cons, labels_cons, labels_cons, hv, add_mul, Complex.add_re]

theorem moment_smul (H : (I → Spin N) → ℝ) (r : ℝ) (f : I → ℝ) (P M : Multiset (I → ℝ)) :
    moment i j H ((r • f) ::ₘ P) M = r * moment i j H (f ::ₘ P) M := by
  rw [moment, moment, ← mean_const_mul]
  refine congrArg (mean _) (funext fun σ => ?_)
  have hv : value i j (r • f) σ = r * value i j f σ := by
    simp only [value, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, Finset.mul_sum]
  rw [labels_cons, labels_cons, hv, mul_assoc, Complex.re_ofReal_mul]

theorem IsTurned.mean_zero {hij : i ≠ j} (h : IsTurned hij H) {P M : Multiset (I → ℝ)}
    (hc : P.card ≠ M.card) (c : ℂ) : mean H (fun σ => (c * labels i j P M σ).re) = 0 := by
  have hd : (P.card : ℝ) - M.card ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hc)
  set t := Real.pi / ((P.card : ℝ) - M.card)
  set U := ((plane hij).single i).turn.rotation t
  have hp : MeasurePreserving (rotateAll (I := I) U) (prior I N) (prior I N) :=
    measurePreserving_pi _ _ (f := fun _ => rotateSpin U) fun _ => rotateSpin_measurePreserving U
  have hF : Continuous fun σ => (c * labels i j P M σ).re * Real.exp (H σ) :=
    (Complex.continuous_re.comp (continuous_const.mul (continuous_labels i j P M))).mul
      h.continuous.rexp
  have hi := integral_map (μ := prior I N) hp.measurable.aemeasurable hF.aestronglyMeasurable
  rw [hp.map_eq] at hi
  have he : Complex.exp ((((P.card : ℝ) - M.card) * t : ℝ) * Complex.I) = -1 := by
    rw [mul_div_cancel₀ _ hd, Complex.exp_pi_mul_I]
  simp only [U, h.turn, labels_rotate, he, neg_mul, one_mul, mul_neg, Complex.neg_re,
    integral_neg] at hi
  rw [mean, show (∫ σ, (c * labels i j P M σ).re * Real.exp (H σ) ∂prior I N) = 0 by
    linarith only [hi], zero_div]

theorem IsTurned.zero {hij : i ≠ j} (h : IsTurned hij H) {P M : Multiset (I → ℝ)}
    (hc : P.card ≠ M.card) : moment i j H P M = 0 := by
  have := h.mean_zero hc 1
  simp only [one_mul] at this
  exact this

theorem hasSum_mean (hH : Continuous H) {X Y : (I → Spin N) → ℂ} (hX : Continuous X)
    (hY : Continuous Y) : HasSum (fun n : ℕ => mean H (fun σ => (X σ * Y σ ^ n).re) / n.factorial)
      (mean H fun σ => (X σ * Complex.exp (Y σ)).re) := by
  have hW : Continuous fun σ => X σ * (Real.exp (H σ) : ℂ) :=
    hX.mul (Complex.continuous_ofReal.comp hH.rexp)
  have hre {F : (I → Spin N) → ℂ} (hF : Continuous F) :
      (∫ σ, F σ * (X σ * (Real.exp (H σ) : ℂ)) ∂prior I N).re =
        ∫ σ, (X σ * F σ).re * Real.exp (H σ) ∂prior I N := by
    have hc : Continuous fun σ => F σ * (X σ * (Real.exp (H σ) : ℂ)) := hF.mul hW
    have hi := integral_re (hc.integrable_of_hasCompactSupport (μ := prior I N)
      (.of_compactSpace _))
    simp only [RCLike.re_to_complex] at hi
    refine hi.symm.trans (integral_congr_ae (.of_forall fun σ => ?_))
    dsimp only
    rw [show F σ * (X σ * (Real.exp (H σ) : ℂ)) = (Real.exp (H σ) : ℂ) * (X σ * F σ) by ring,
      Complex.re_ofReal_mul, mul_comm]
  have h1 (n : ℕ) := hre (F := fun σ => Y σ ^ n) (hY.pow n)
  have h2 := hre (F := fun σ => Complex.exp (Y σ)) (Complex.continuous_exp.comp hY)
  have h := (Complex.hasSum_re (hasSum_exp_integral (prior I N) hW hY 1)).div_const (partition H)
  simp only [one_pow, Complex.ofReal_one, one_mul, Complex.re_ofReal_mul, h1, h2] at h
  refine h.congr_fun fun n => ?_
  rw [mean]
  ring

/-- The source reading with a signed negative window selects the moment of net charge zero. -/
theorem IsTurned.series {hij : i ≠ j} (h : IsTurned hij H) (D : I → ℝ) (P M : List (I → ℝ)) :
    HasSum (fun n : ℕ => if P.length = n + M.length then
        (-1) ^ M.length * moment i j H P (List.replicate n D ++ M : List _) / n.factorial else 0)
      (reading H i [] (ray i j (-1) (-D)) (rays i j P M)) := by
  have hv (σ : I → Spin N) : signal i (ray i j (-1) (-D)) σ = Complex.I * conj (value i j D σ) := by
    have hn : value i j (-D) σ = -value i j D σ := by
      simp [value, Finset.sum_neg_distrib]
    rw [signal_minus hij, hn, map_neg]
    ring
  have hs := hasSum_mean (X := tags i (rays i j P M)) (Y := signal i (ray i j (-1) (-D)))
    h.continuous (continuous_tags i _) (continuous_signal i _)
  have he : (mean H fun σ => (tags i (rays i j P M) σ *
      Complex.exp (signal i (ray i j (-1) (-D)) σ)).re) =
      reading H i [] (ray i j (-1) (-D)) (rays i j P M) := by
    refine congrArg (mean H) (funext fun σ => ?_)
    simp only [factors, List.map_nil, List.prod_nil, one_mul]
  rw [he] at hs
  refine hs.congr_fun fun n => ?_
  have hl (σ : I → Spin N) : tags i (rays i j P M) σ * signal i (ray i j (-1) (-D)) σ ^ n =
      (-Complex.I) ^ (P.length + M.length) * Complex.I ^ n *
        labels i j P (List.replicate n D ++ M : List _) σ := by
    rw [tags_rays hij, hv, mul_pow, labels, labels]
    simp only [Multiset.map_coe, Multiset.prod_coe, List.map_append, List.map_replicate,
      List.prod_append, List.prod_replicate]
    ring
  simp only [hl]
  split_ifs with hn
  · have hp : (-Complex.I) ^ (P.length + M.length) * Complex.I ^ n = (((-1) ^ M.length : ℝ) : ℂ) := by
      rw [hn, show n + M.length + M.length = n + 2 * M.length by ring, pow_add, mul_right_comm,
        ← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow, one_mul, pow_mul, neg_sq, Complex.I_sq]
      push_cast
      rfl
    simp only [hp, Complex.re_ofReal_mul, mean_const_mul]
    rfl
  · rw [h.mean_zero (by simpa using hn), zero_div]

theorem IsTurned.reading_eq {hij : i ≠ j} (h : IsTurned hij H) (D : I → ℝ) {P M : List (I → ℝ)}
    {n : ℕ} (hn : P.length = n + M.length) :
    reading H i [] (ray i j (-1) (-D))
      (rays i j P M) =
        (-1) ^ M.length * moment i j H P (List.replicate n D ++ M : List _) / n.factorial := by
  refine (h.series D P M).unique ?_
  have hs := hasSum_single (f := fun l : ℕ => if P.length = l + M.length then
    (-1) ^ M.length * moment i j H P (List.replicate l D ++ M : List _) / l.factorial else 0) n
    fun l hl => ite_eq_right (by omega)
  simpa only [hn, ite_true] using hs

theorem IsTurned.reading_zero {hij : i ≠ j} (h : IsTurned hij H) (D : I → ℝ) {P M : List (I → ℝ)}
    (hn : P.length < M.length) :
    reading H i [] (ray i j (-1) (-D))
      (rays i j P M) = 0 := by
  refine (h.series D P M).unique ?_
  have he (l : ℕ) : ¬ P.length = l + M.length := by omega
  simp only [he, ite_false]
  exact hasSum_zero

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam
end
