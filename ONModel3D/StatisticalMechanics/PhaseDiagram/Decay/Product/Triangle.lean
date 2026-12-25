module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Balance
public import ONModel3D.StatisticalMechanics.LeeYang.Interaction
public import Mathlib.Algebra.QuadraticDiscriminant

/-! The triangle inequality for four labels with an arbitrary background on a
finite ferromagnetic graph with any number of components,
large-charge/labelexchange.md, (1). The constant is one. The proof reads the
discriminant of the Rayleigh inequality with two first order factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

open MeasureTheory
open StatisticalMechanics.LeeYang (mean Axis Admits admits_field linearField)
open LayerBridge.Capacity (exchange continuous_exchange mean_add mean_const_mul)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (tags continuous_tags)

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ}

theorem admits_exchange [Nonempty I] (i : Fin N) (u v : E → I) (hJ : ∀ e, 0 ≤ J e) :
    Admits i (exchange (N := N) u v J) := by
  have h := (admits_field i (0 : I → Fin N → ℝ)).edges Finset.univ u v (J := J) fun e _ => hJ e
  convert h using 1
  funext σ
  simp [exchange, linearField]

/-- A quadratic inequality on the line gives the triangle inequality for the
three products. -/
theorem triangle_of_line {A p q r s : ℝ} (hA : 0 ≤ A) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (h : ∀ x : ℝ, x * A ≤ (p + x * q) * (r + x * s)) :
    √A ≤ √(p * s) + √(q * r) ∧ √(p * s) ≤ √A + √(q * r) := by
  have hd := discrim_le_zero (a := q * s) (b := p * s + q * r - A) (c := p * r)
    fun x => by linarith only [h x]
  rw [discrim] at hd
  have h1 := Real.sq_sqrt hA
  have h2 := Real.sq_sqrt (mul_nonneg hp hs)
  have h3 := Real.sq_sqrt (mul_nonneg hq hr)
  have g1 := Real.sqrt_nonneg A
  have g2 := Real.sqrt_nonneg (p * s)
  have g3 := Real.sqrt_nonneg (q * r)
  have hk : (√(p * s) * √(q * r)) ^ 2 = q * s * (p * r) := by
    rw [mul_pow, h2, h3]
    ring
  have hb : |p * s + q * r - A| ≤ 2 * (√(p * s) * √(q * r)) :=
    abs_le_of_sq_le_sq (by rw [mul_pow, hk]; linarith only [hd]) (by positivity)
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  constructor
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [h1, add_sq, h2, h3]
    linarith only [hl]
  · by_contra! hn
    have hm := mul_self_lt_mul_self (by positivity) (lt_tsub_iff_right.mpr hn)
    rw [← sq, ← sq, h1, sub_sq, h2, h3] at hm
    linarith only [hm, hu]

theorem sheared_two (i : Fin N) (r s : ℝ) (a b : Axis I N → ℝ) (k : List (Axis I N → ℝ)) :
    sheared (exchange u v J) i [(r, a), (s, b)] k =
      mean (exchange u v J) (fun σ => (tags i k σ).re) +
      r * mean (exchange u v J) (fun σ => (tags i (a :: k) σ).re) +
      s * mean (exchange u v J) (fun σ => (tags i (b :: k) σ).re) +
      r * s * mean (exchange u v J) (fun σ => (tags i (a :: b :: k) σ).re) := by
  have hc (l) : Continuous fun σ : I → Spin N => (tags i l σ).re :=
    Complex.continuous_re.comp (continuous_tags i l)
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  have aux {F G : (I → Spin N) → ℝ} (hF : Continuous F) (hG : Continuous G) (t : ℝ) :
      mean (exchange u v J) F + t * mean (exchange u v J) G =
        mean (exchange u v J) (fun σ => F σ + t * G σ) := by
    rw [mean_add _ hF (hG.const_mul t) hH, mean_const_mul]
  have hs {F G : (I → Spin N) → ℝ} (hF : Continuous F) (hG : Continuous G) (t : ℝ) :
      Continuous (fun σ => F σ + t * G σ) := hF.add (hG.const_mul t)
  rw [sheared, aux (hc _) (hc _), aux (hs (hc _) (hc _) _) (hc _),
    aux (hs (hs (hc _) (hc _) _) (hc _) _) (hc _)]
  refine congrArg _ (funext fun σ => ?_)
  rw [← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul,
    ← Complex.add_re, ← Complex.add_re, ← Complex.add_re]
  congr 1
  simp only [slopes, tags, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  push_cast
  ring

theorem tags_perm (i : Fin N) {k l : List (Axis I N → ℝ)} (h : k.Perm l) :
    tags i k = tags i l := funext fun _ => (h.map _).prod_eq

/-- The reading of a table written with a rearranged list of directions. -/
theorem mean_perm (hij : i ≠ j) {k : List (Axis I N → ℝ)} (P M : List (I → ℝ))
    (h : k.Perm (rays i j P M)) :
    mean (exchange u v J) (fun σ => (tags i k σ).re) = (-1) ^ M.length * table u v J i j P M := by
  rw [tags_perm i h, mean_tags hij]

/-- The three products of a table with four further labels, two of them read as
first order factors. -/
theorem products [Nonempty I] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (r : ℝ) {a b : I → ℝ}
    {c d : Axis I N → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ∈ LeeYang.causal I i)
    (hd : d ∈ LeeYang.causal I i) {P M : List (I → ℝ)} (hP : ∀ f ∈ P, 0 ≤ f)
    (hM : ∀ f ∈ M, 0 ≤ f) :
    sheared (exchange u v J) i [(r, c), (1, d)] (rays i j (a :: b :: P) M) *
        sheared (exchange u v J) i [(r, c), (1, d)] (rays i j P M) ≤
      sheared (exchange u v J) i [(r, c), (1, d)] (rays i j (b :: P) M) *
        sheared (exchange u v J) i [(r, c), (1, d)] (rays i j (a :: P) M) := by
  refine sheared_causal (admits_exchange i u v hJ) (ray_causal hij ha (by simp))
    (ray_causal hij hb (by simp)) ?_ (rays_causal hij hP hM)
  simpa using ⟨hc, hd⟩

variable (hij : i ≠ j) (r : ℝ) (c d : I → ℝ) (P M : List (I → ℝ))
include hij

theorem sheared_negative :
    sheared (exchange u v J) i [(r, ray i j (-1) c), (1, ray i j (-1) d)] (rays i j P M) =
      (-1) ^ M.length * (table u v J i j P M - r * table u v J i j P (c :: M : List _) -
        table u v J i j P (d :: M : List _) + r * table u v J i j P (c :: d :: M : List _)) := by
  have h (e : I → ℝ) (M : List (I → ℝ)) :
      (ray i j (-1) e :: rays i j P M).Perm (rays i j P (e :: M)) := List.perm_middle.symm
  rw [sheared_two, mean_tags hij, mean_perm hij _ _ (h c M), mean_perm hij _ _ (h d M),
    mean_perm hij _ _ (((h d M).cons _).trans (h c (d :: M)))]
  simp only [List.length_cons, pow_succ]
  ring

theorem sheared_mixed :
    sheared (exchange u v J) i [(r, ray i j (-1) c), (1, ray i j 1 d)] (rays i j P M) =
      (-1) ^ M.length * (table u v J i j P M - r * table u v J i j P (c :: M : List _) +
        table u v J i j (d :: P : List _) M -
        r * table u v J i j (d :: P : List _) (c :: M : List _)) := by
  have h (P : List (I → ℝ)) :
      (ray i j (-1) c :: rays i j P M).Perm (rays i j P (c :: M)) := List.perm_middle.symm
  rw [sheared_two, mean_tags hij, mean_perm hij _ _ (h P),
    mean_perm hij (k := ray i j 1 d :: rays i j P M) (d :: P) M (.refl _),
    mean_perm hij (k := ray i j (-1) c :: ray i j 1 d :: rays i j P M) _ _ (h (d :: P))]
  simp only [List.length_cons, pow_succ]
  ring

theorem sheared_positive :
    sheared (exchange u v J) i [(r, ray i j 1 c), (1, ray i j 1 d)] (rays i j P M) =
      (-1) ^ M.length * (table u v J i j P M + r * table u v J i j (c :: P : List _) M +
        table u v J i j (d :: P : List _) M + r * table u v J i j (c :: d :: P : List _) M) := by
  rw [sheared_two, mean_tags hij, 
    mean_perm hij (k := ray i j 1 c :: rays i j P M) (c :: P) M (.refl _),
    mean_perm hij (k := ray i j 1 d :: rays i j P M) (d :: P) M (.refl _),
    mean_perm hij (k := ray i j 1 c :: ray i j 1 d :: rays i j P M) (c :: d :: P) M (.refl _)]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end
