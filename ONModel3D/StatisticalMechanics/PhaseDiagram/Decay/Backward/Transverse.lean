module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Mean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Mean
public import ONModel3D.StatisticalMechanics.LeeYang.Taylor

/-! Means of planar labels on a finite graph against one coordinate of a third colour, for
positive/orbit.md (2). The label of the plane of the first and the third colour is a
combination of the two planar labels and of the third coordinate, and its square reads
the part of the second moment without trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open MeasureTheory (integral_congr_ae)
open StatisticalMechanics.LeeYang (mean prior partition series_integral)
open LayerBridge.Capacity (exchange continuous_exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open FixedCenter.Large.Charge
open Product Graph.Source
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j m : Fin N}
  {u v : E → I} {J : E → ℝ} {P M : Multiset (I → ℝ)} {W : I → ℝ} {F G : (I → Spin N) → ℂ} {x : I}

theorem average_rotate (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (hF : Continuous F) :
    average u v J (fun σ => F (rotateAll U σ)) = average u v J F :=
  Contact.Spectrum.cmean_rotate U hF

theorem average_add (hF : Continuous F) (hG : Continuous G) :
    average u v J (fun σ => F σ + G σ) = average u v J F + average u v J G :=
  Contact.Spectrum.cmean_add (continuous_exchange (u := u) (v := v) (J := J) N) hF hG

/-- A mean is real if a rotation of all spins conjugates the observable. -/
theorem average_real (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (hF : Continuous F)
    (h : ∀ σ, F (rotateAll U σ) = conj (F σ)) :
    average u v J F = (mean (exchange u v J) fun σ => (F σ).re : ℝ) := by
  have hc : average u v J (fun σ => conj (F σ)) = conj (average u v J F) := by
    rw [average, average, map_div₀, Complex.conj_ofReal, ← _root_.integral_conj]
    simp only [map_mul, Complex.conj_ofReal]
  have hr := average_rotate (u := u) (v := v) (J := J) U hF
  simp only [h] at hr
  rw [hc] at hr
  rw [← average_re hF]
  exact (Complex.conj_eq_iff_re.mp hr).symm

theorem flip_apply (k l : Fin N) (s : Spin N) :
    (rotateSpin (Graph.Source.flip k) s).val l = if l = k then -s.val l else s.val l := by
  change (Graph.Source.flip k s.val) l = _
  rw [Graph.Source.flip, LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases h : l = k <;> simp [h]

theorem value_flip (hi : m ≠ i) (hj : m ≠ j) (f : I → ℝ) (σ : I → Spin N) :
    value i j f (rotateAll (Graph.Source.flip m) σ) = value i j f σ := by
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [coord, coord, rotateAll, flip_apply, flip_apply, ite_eq_right hi.symm, ite_eq_right hj.symm]

omit [Fintype I] in
theorem third_rotate (hij : i ≠ j) (hi : m ≠ i) (hj : m ≠ j) (t : ℝ) (σ : I → Spin N) (x : I) :
    (rotateAll (((plane hij).single i).turn.rotation t) σ x).val m = (σ x).val m := by
  have hs : (plane hij).sign m = 0 := by simp [plane, hi, hj]
  have h := (plane hij).coordinate_single (c := i) (by simp [plane]) t (σ x).val m
  rw [Pairing.phase, ite_eq_right hi, ite_eq_right (by simpa [plane] using hj), one_mul,
    (plane hij).coordinate_zero hs, (plane hij).coordinate_zero hs, Complex.ofReal_inj] at h
  exact h

omit [Fintype I] in
theorem continuous_third (m : Fin N) (x : I) : Continuous fun σ : I → Spin N => (σ x).val m :=
  (EuclideanSpace.proj m).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))

/-- The second moment at `x` without trace against a table. -/
def spare (u v : E → I) (J : E → ℝ) (i j m : Fin N) (P M : Multiset (I → ℝ)) (x : I) : ℝ :=
  mean (exchange u v J) fun σ =>
    (labels i j P M σ).re * (‖coord i j (σ x)‖ ^ 2 / 2 - (σ x).val m ^ 2)

/-- The part of the second moment without trace. -/
def bulk (i j m : Fin N) (x : I) (σ : I → Spin N) : ℝ :=
  ‖coord i j (σ x)‖ ^ 2 / 2 - (σ x).val m ^ 2

omit [Fintype I] in
theorem continuous_bulk (i j m : Fin N) (x : I) : Continuous (bulk i j m x) :=
  ((((continuous_coord i j).comp (continuous_apply x)).norm.pow 2).div_const 2).sub
    ((continuous_third m x).pow 2)

theorem continuous_labels_bulk (P M : Multiset (I → ℝ)) (x : I) :
    Continuous fun σ : I → Spin N => labels i j P M σ * (bulk i j m x σ : ℂ) :=
  (continuous_labels i j P M).mul (Complex.continuous_ofReal.comp (continuous_bulk i j m x))

theorem average_bulk (hij : i ≠ j) (hj : m ≠ j) (P M : Multiset (I → ℝ)) (x : I) :
    average u v J (fun σ => labels i j P M σ * (bulk i j m x σ : ℂ)) =
      (spare u v J i j m P M x : ℂ) := by
  rw [average_real (Graph.Source.flip j) (continuous_labels_bulk P M x) fun σ => ?_]
  · simp only [Complex.re_mul_ofReal]
    rfl
  · rw [labels_flip hij, map_mul, Complex.conj_ofReal, bulk, bulk, rotateAll, coord_flip hij,
      Complex.norm_conj, flip_apply, ite_eq_right hj]

/-- Only balanced tables see the second moment. -/
theorem spare_zero (hij : i ≠ j) (hi : m ≠ i) (hj : m ≠ j) (h : P.card ≠ M.card) :
    spare u v J i j m P M x = 0 := by
  have hd : (P.card : ℝ) - M.card ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne h)
  have hr := average_rotate (u := u) (v := v) (J := J)
    (((plane hij).single i).turn.rotation (Real.pi / ((P.card : ℝ) - M.card)))
    (continuous_labels_bulk (i := i) (j := j) (m := m) P M x)
  have he : Complex.exp ((((P.card : ℝ) - M.card) * (Real.pi / ((P.card : ℝ) - M.card)) : ℝ) *
      Complex.I) = -1 := by rw [mul_div_cancel₀ _ hd, Complex.exp_pi_mul_I]
  have hb (t : ℝ) (σ : I → Spin N) :
      bulk i j m x (rotateAll (((plane hij).single i).turn.rotation t) σ) = bulk i j m x σ := by
    classical
    have hv := value_rotate hij t (Pi.single x 1) σ
    have hc (τ : I → Spin N) : value i j (Pi.single x 1) τ = coord i j (τ x) := by
      rw [value, Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun y _ hy => by
        rw [Pi.single_eq_of_ne hy, Complex.ofReal_zero, zero_mul]]
      simp
    rw [hc, hc] at hv
    rw [bulk, bulk, third_rotate hij hi hj, hv, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [labels_rotate, he, hb, mul_assoc] at hr
  rw [average_const_mul (-1) fun σ : I → Spin N => labels i j P M σ * (bulk i j m x σ : ℂ),
    average_bulk hij hj, neg_one_mul] at hr
  have : -(spare u v J i j m P M x) = spare u v J i j m P M x := by exact_mod_cast hr
  linarith

/-- A table is not correlated with an odd power of the third coordinate. -/
theorem average_third (hi : m ≠ i) (hj : m ≠ j) (P M : Multiset (I → ℝ)) (x : I) :
    average u v J (fun σ => labels i j P M σ * ((σ x).val m : ℂ)) = 0 := by
  have hc : Continuous fun σ : I → Spin N => labels i j P M σ * ((σ x).val m : ℂ) :=
    (continuous_labels i j P M).mul (Complex.continuous_ofReal.comp (continuous_third m x))
  have hr := average_rotate (u := u) (v := v) (J := J) (Graph.Source.flip m) hc
  have he (σ : I → Spin N) : labels i j P M (rotateAll (Graph.Source.flip m) σ) *
      ((rotateAll (Graph.Source.flip m) σ x).val m : ℂ) = -1 * (labels i j P M σ * ((σ x).val m : ℂ)) := by
    have hl : labels i j P M (rotateAll (Graph.Source.flip m) σ) = labels i j P M σ := by
      simp only [labels, value_flip hi hj]
    rw [hl, rotateAll, flip_apply, ite_eq_left rfl]
    push_cast
    ring
  simp only [he] at hr
  rw [average_const_mul (-1) fun σ : I → Spin N => labels i j P M σ * ((σ x).val m : ℂ)] at hr
  linear_combination -(1 / 2 : ℂ) * hr

/-- An exponential source with finitely many terms. -/
theorem average_series (hF : Continuous F) (W : I → ℝ) (c : ℂ) (S : Finset ℕ)
    (h : ∀ n ∉ S, average u v J (fun σ => F σ * conj (value i j W σ) ^ n) = 0) :
    average u v J (fun σ => F σ * Complex.exp (c * conj (value i j W σ))) =
      ∑ n ∈ S, c ^ n / n.factorial * average u v J (fun σ => F σ * conj (value i j W σ) ^ n) := by
  have hZ : (partition (exchange (N := N) u v J) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (LeeYang.partition_pos (continuous_exchange (u := u) (v := v) (J := J) N)).ne'
  let w (σ : I → Spin N) := F σ * (Real.exp (exchange u v J σ) : ℂ)
  have hw : Continuous w := hF.mul (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_exchange (u := u) (v := v) (J := J) N)))
  have hm (n : ℕ) : (∫ σ, conj (value i j W σ) ^ n * w σ ∂prior I N) =
      partition (exchange (N := N) u v J) *
        average u v J (fun σ => F σ * conj (value i j W σ) ^ n) := by
    rw [average, mul_div_cancel₀ _ hZ]
    exact integral_congr_ae (.of_forall fun σ => by simp only [w]; ring)
  have hs := series_integral (Complex.continuous_conj.comp (continuous_value (N := N) i j W)) hw c
  simp only [Function.comp_def, hm] at hs
  rw [tsum_eq_sum (s := S) fun n hn => by rw [h n hn, mul_zero, mul_zero]] at hs
  rw [average, div_eq_iff hZ, Finset.sum_mul]
  refine Eq.trans ?_ (hs.symm.trans (Finset.sum_congr rfl fun n _ => by ring))
  exact integral_congr_ae (.of_forall fun σ => by simp only [w]; ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
