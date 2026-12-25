module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Root
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Source
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Triangle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row.Positive

/-! The interlacing at one site on a finite ferromagnetic graph, positive/orbit.md (1) and
reconnect/relation.md (2). The polynomials of `Source` are values of a source function in
causal directions, hence they form stable pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open Polynomial
open MeasureTheory (integral_congr_ae)
open StatisticalMechanics.LeeYang (Axis signal causal partition prior signal_eq_sum)
open LayerBridge.Capacity (exchange continuous_exchange)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (tags)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Product Graph.Source
open Decay.Graph (mass)
open Graph.Row (Stable)
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {N : ℕ+} {i j m : Fin N}
  {u v : E → I} {J : E → ℝ} {P : Multiset (I → ℝ)} {W p : I → ℝ} {x : I} {k : ℕ}

omit [DecidableEq I] in
/-- The source function along the outer window as a mean. -/
theorem source_average (hij : i ≠ j) (l : List (Axis I N → ℝ)) (w : Axis I N → ℝ) (y t : ℂ) :
    source (exchange u v J) i [] l 0 w y (ray i j (-1) W) t =
      partition (exchange (N := N) u v J) * average u v J (fun σ =>
        tags i l σ * (1 + y * signal i w σ) * Complex.exp (-Complex.I * t * conj (value i j W σ))) := by
  have hZ : (partition (exchange (N := N) u v J) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (LeeYang.partition_pos (continuous_exchange (u := u) (v := v) (J := J) N)).ne'
  rw [average, mul_div_cancel₀ _ hZ, source]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h0 : signal i (0 : Axis I N → ℝ) σ = 0 := by simp [signal_eq_sum]
  simp only [Graph.Source.weight, h0, Complex.exp_zero, one_mul, slopes, List.map_nil, List.prod_nil, mul_one,
    signal_minus hij]
  rw [show t * (-Complex.I * conj (value i j W σ)) = -Complex.I * t * conj (value i j W σ) by ring]
  ring

omit [DecidableEq I] in
/-- A source function which is a pair of real polynomials gives a stable pair. -/
theorem stable_of_source [Nonempty I] (hJ : ∀ e, 0 ≤ J e) (hij : i ≠ j) (hW : 0 ≤ W)
    {l : List (Axis I N → ℝ)} {w : Axis I N → ℝ} (hl : ∀ a ∈ l, a ∈ causal I i)
    (hw : w ∈ causal I i) {M K : ℝ[X]} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ y t, source (exchange u v J) i [] l 0 w y (ray i j (-1) W) t =
      c * (aeval t M + y * aeval t K)) :
    (K ≠ 0 → Stable M K) ∧ (M ≠ 0 → ∀ t : ℂ, 0 < t.im → aeval t M ≠ 0) := by
  have hr {q : ℝ[X]} (hq : q ≠ 0) : ∃ r : ℝ, q.eval r ≠ 0 := by
    by_contra! hn
    exact hq (Polynomial.funext fun r => by rw [hn r, eval_zero])
  have he (q : ℝ[X]) (r : ℝ) : aeval (r : ℂ) q = ((q.eval r : ℝ) : ℂ) :=
    aeval_algebraMap_apply_eq_algebraMap_eval r q
  have hs {y : ℂ} (hy : 0 < y.im ∨ y = 0) {s t : ℂ} (hn : aeval s M + y * aeval s K ≠ 0)
      (ht : 0 < t.im) : aeval t M + y * aeval t K ≠ 0 := by
    have hv := source_ne_zero (admits_exchange (N := N) i u v hJ) (l := []) (k := l) (v := 0)
      (w := w) (e := ray i j (-1) W) (s := s) rfl hw (ray_causal hij hW (by simp)) (by simp) hl hy
      (by rw [h]; exact mul_ne_zero hc hn) ht
    rw [h] at hv
    exact right_ne_zero_of_mul hv
  refine ⟨fun hK t y ht hy => ?_, fun hM t ht => ?_⟩
  · obtain ⟨r, hr⟩ := hr hK
    refine hs (Or.inl hy) (s := r) (fun h0 => ?_) ht
    rw [he, he] at h0
    have h1 := congrArg Complex.im h0
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_mul_ofReal, Complex.zero_im] at h1
    exact (mul_ne_zero hy.ne' hr) h1
  · obtain ⟨r, hr⟩ := hr hM
    have h1 := hs (y := 0) (Or.inr rfl) (s := r) (t := t) (by
      rw [zero_mul, add_zero, he]
      exact Complex.ofReal_ne_zero.mpr hr) ht
    simpa using h1

theorem signal_spot (hi : m ≠ i) (x : I) (σ : I → Spin N) :
    signal i (ray i m 1 (spot x)) σ = -Complex.I * coord i m (σ x) := by
  rw [signal_plus hi.symm, value_spot]

omit [Fintype I] in
theorem spot_nonneg (x : I) : (0 : I → ℝ) ≤ spot x := Pi.single_nonneg.mpr zero_le_one

/-- The quadratic polynomial of the labels `P` at the site `x`. -/
abbrev quadOf (u v : E → I) (J : E → ℝ) (i j m : Fin N) (P : Multiset (I → ℝ)) (W : I → ℝ) (x : I)
    (k : ℕ) : ℝ[X] :=
  quad k (both u v J i j P W x) (time u v J i j m P W x) (mass u v J i j W (spot x ::ₘ spot x ::ₘ P))

theorem aeval_quad (k : ℕ) (U T Q : ℝ) (t : ℂ) : aeval t (quad k U T Q) =
    t ^ k * (U - 4 * T * t ^ 2 + Q * t ^ 4) := by
  simp only [quad, map_mul, map_pow, map_add, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap]
  push_cast
  ring

theorem aeval_line (k : ℕ) (V L : ℝ) (t : ℂ) : aeval t (line k V L) =
    2 * t ^ k * (V - L * t ^ 2) := by
  simp only [line, map_mul, map_pow, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap]
  push_cast
  ring

/-- One and two labels at `x`. -/
theorem source_one (hij : i ≠ j) (hi : m ≠ i) (hj : m ≠ j) (L : List (I → ℝ))
    (hP : L.length = k + 2) (y t : ℂ) :
    source (exchange u v J) i [] (ray i m 1 (spot x) :: rays i j L []) 0 (ray i m 1 (spot x)) y
        (ray i j (-1) W) t =
      partition (exchange (N := N) u v J) * ((-Complex.I) ^ (2 * k + 4) / 4) *
        (aeval t (line (k + 1) (near u v J i j L W x) (mass u v J i j W (spot x ::ₘ L))) +
          y * aeval t (quadOf u v J i j m L W x k)) := by
  have hcard : (L : Multiset (I → ℝ)).card = k + 2 := hP
  have h1 := series_one (u := u) (v := v) (J := J) (W := W) (x := x) hij hi hj hcard (-Complex.I * t)
  have h2 := series_two (u := u) (v := v) (J := J) (W := W) (x := x) hij hi hj hcard (-Complex.I * t)
  let e (σ : I → Spin N) := Complex.exp (-Complex.I * t * conj (value i j W σ))
  have ce : Continuous e := (continuous_const.mul
    (Complex.continuous_conj.comp (continuous_value i j W))).cexp
  have cc : Continuous fun σ : I → Spin N => coord i m (σ x) :=
    (QuantumFieldTheory.SpinField.Critical.Charge.continuous_coord i m).comp (continuous_apply x)
  have hf (σ : I → Spin N) : tags i (ray i m 1 (spot x) :: rays i j L []) σ *
      (1 + y * signal i (ray i m 1 (spot x)) σ) * e σ =
        (-Complex.I) ^ (k + 3) * (labels i j L 0 σ * coord i m (σ x) * e σ) +
          y * (-Complex.I) ^ (k + 4) * (labels i j L 0 σ * coord i m (σ x) ^ 2 * e σ) := by
    have ht := tags_rays hij L [] σ
    rw [List.length_nil, add_zero, hP] at ht
    rw [show tags i (ray i m 1 (spot x) :: rays i j L []) σ =
      signal i (ray i m 1 (spot x)) σ * tags i (rays i j L []) σ by simp [tags], ht, signal_spot hi]
    simp only [Multiset.coe_nil]
    ring
  have c1 : Continuous fun σ : I → Spin N =>
      (-Complex.I) ^ (k + 3) * (labels i j L 0 σ * coord i m (σ x) * e σ) :=
    continuous_const.mul (((continuous_labels i j L 0).mul cc).mul ce)
  have c2 : Continuous fun σ : I → Spin N =>
      y * (-Complex.I) ^ (k + 4) * (labels i j L 0 σ * coord i m (σ x) ^ 2 * e σ) :=
    continuous_const.mul (((continuous_labels i j L 0).mul (cc.pow 2)).mul ce)
  rw [source_average hij]
  change _ * average u v J (fun σ => tags i (ray i m 1 (spot x) :: rays i j L []) σ *
    (1 + y * signal i (ray i m 1 (spot x)) σ) * e σ) = _
  simp only [hf]
  rw [average_add c1 c2, average_const_mul, average_const_mul, h1, h2, aeval_line, aeval_quad]
  have hI : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  have hI4 : (-Complex.I) ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hI]; norm_num
  simp only [mul_pow, hI, hI4]
  ring

/-- Two labels at `x` and one further label `p`. -/
theorem source_two (hij : i ≠ j) (hi : m ≠ i) (hj : m ≠ j) (L : List (I → ℝ)) (p : I → ℝ)
    (hP : L.length = k + 2) (y t : ℂ) :
    source (exchange u v J) i []
        (ray i m 1 (spot x) :: ray i m 1 (spot x) :: rays i j L []) 0 (ray i j 1 p) y
        (ray i j (-1) W) t =
      partition (exchange (N := N) u v J) * ((-Complex.I) ^ (2 * k + 4) / 4) *
        (aeval t (quadOf u v J i j m L W x k) +
          y * aeval t (-quadOf u v J i j m (p ::ₘ L) W x (k + 1))) := by
  have hcard : (L : Multiset (I → ℝ)).card = k + 2 := hP
  have hcard' : (p ::ₘ (L : Multiset (I → ℝ))).card = k + 1 + 2 := by
    rw [Multiset.card_cons, hcard]
  have h1 := series_two (u := u) (v := v) (J := J) (W := W) (x := x) hij hi hj hcard (-Complex.I * t)
  have h2 := series_two (u := u) (v := v) (J := J) (W := W) (x := x) hij hi hj hcard' (-Complex.I * t)
  let e (σ : I → Spin N) := Complex.exp (-Complex.I * t * conj (value i j W σ))
  have ce : Continuous e := (continuous_const.mul
    (Complex.continuous_conj.comp (continuous_value i j W))).cexp
  have cc : Continuous fun σ : I → Spin N => coord i m (σ x) ^ 2 :=
    ((QuantumFieldTheory.SpinField.Critical.Charge.continuous_coord i m).comp
      (continuous_apply x)).pow 2
  have hf (σ : I → Spin N) : tags i (ray i m 1 (spot x) :: ray i m 1 (spot x) :: rays i j L []) σ *
      (1 + y * signal i (ray i j 1 p) σ) * e σ =
        (-Complex.I) ^ (k + 4) * (labels i j L 0 σ * coord i m (σ x) ^ 2 * e σ) +
          y * (-Complex.I) ^ (k + 5) *
            (labels i j (p ::ₘ (L : Multiset (I → ℝ))) 0 σ * coord i m (σ x) ^ 2 * e σ) := by
    have ht := tags_rays hij L [] σ
    rw [List.length_nil, add_zero, hP] at ht
    rw [show tags i (ray i m 1 (spot x) :: ray i m 1 (spot x) :: rays i j L []) σ =
      signal i (ray i m 1 (spot x)) σ * (signal i (ray i m 1 (spot x)) σ * tags i (rays i j L []) σ)
        by simp [tags], ht, signal_spot hi, signal_plus hij, labels_left]
    simp only [Multiset.coe_nil]
    ring
  have c1 : Continuous fun σ : I → Spin N =>
      (-Complex.I) ^ (k + 4) * (labels i j L 0 σ * coord i m (σ x) ^ 2 * e σ) :=
    continuous_const.mul (((continuous_labels i j L 0).mul cc).mul ce)
  have c2 : Continuous fun σ : I → Spin N => y * (-Complex.I) ^ (k + 5) *
      (labels i j (p ::ₘ (L : Multiset (I → ℝ))) 0 σ * coord i m (σ x) ^ 2 * e σ) :=
    continuous_const.mul (((continuous_labels i j _ 0).mul cc).mul ce)
  rw [source_average hij]
  change _ * average u v J (fun σ =>
    tags i (ray i m 1 (spot x) :: ray i m 1 (spot x) :: rays i j L []) σ *
      (1 + y * signal i (ray i j 1 p) σ) * e σ) = _
  simp only [hf]
  rw [average_add c1 c2, average_const_mul, average_const_mul, h1, h2, map_neg, aeval_quad,
    aeval_quad]
  have hI : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  have hI4 : (-Complex.I) ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hI]; norm_num
  have hI6 : (-Complex.I) ^ (2 * k + 6) = -(-Complex.I) ^ (2 * k + 4) := by
    rw [show 2 * k + 6 = 2 * k + 4 + 2 by ring, pow_add, hI, mul_neg_one]
  simp only [mul_pow, hI, hI4]
  linear_combination (partition (exchange (N := N) u v J) : ℂ) * y / 4 * t ^ (k + 1) *
    (both u v J i j (p ::ₘ (L : Multiset (I → ℝ))) W x -
      4 * time u v J i j m (p ::ₘ (L : Multiset (I → ℝ))) W x * t ^ 2 +
        mass u v J i j W (spot x ::ₘ spot x ::ₘ p ::ₘ (L : Multiset (I → ℝ))) * t ^ 4) * hI6

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
