module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Descent
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic

/-! The covariance of a positive form is at most its trail sum,
dimer-hit/color-wick.md, lines 116–134 and 157–205. The steps are refined until the cubic
errors vanish, and the residual of the mean stays zero along the descent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Finset Filter
open scoped ComplexConjugate Topology

variable {ι : Type*}

section Refine

theorem blend_append (L L' : List (ι → ℝ)) (s t : ι) :
    blend (L ++ L') s t = blend L s t + blend L' s t := by
  induction L with
  | nil => simp [blend]
  | cons y L ih => simp only [List.cons_append, blend, ih]; ring

/-- Every vector is split into `m` equal parts. -/
def refine (m : ℕ) : List (ι → ℝ) → List (ι → ℝ)
  | [] => []
  | y :: L => List.replicate m (fun s => y s / √m) ++ refine m L

theorem length_refine (m : ℕ) (L : List (ι → ℝ)) : (refine m L).length = L.length * m := by
  induction L with
  | nil => simp [refine]
  | cons y L ih =>
    rw [refine, List.length_append, List.length_replicate, ih, List.length_cons]
    ring

theorem mem_refine {m : ℕ} {L : List (ι → ℝ)} {z : ι → ℝ} (hz : z ∈ refine m L) :
    ∃ y ∈ L, z = fun s => y s / √m := by
  induction L with
  | nil => simp [refine] at hz
  | cons y L ih =>
    rw [refine, List.mem_append] at hz
    rcases hz with hz | hz
    · exact ⟨y, List.mem_cons_self, List.eq_of_mem_replicate hz⟩
    · obtain ⟨w, hw, h⟩ := ih hz
      exact ⟨w, List.mem_cons_of_mem _ hw, h⟩

theorem blend_refine {m : ℕ} (hm : 0 < m) (L : List (ι → ℝ)) (s t : ι) :
    blend (refine m L) s t = blend L s t := by
  have hr (n : ℕ) (y : ι → ℝ) : blend (List.replicate n y) s t = n * (y s * y t) := by
    induction n with
    | zero => simp [blend]
    | succ n ih =>
      rw [List.replicate_succ]
      simp only [blend, ih]
      push_cast
      ring
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  induction L with
  | nil => rfl
  | cons y L ih =>
    rw [refine, blend_append, ih, hr, blend]
    have : (m:ℝ) * (y s / √m * (y t / √m)) = y s * y t := by
      have h := Real.mul_self_sqrt hm'.le
      field_simp
      rw [sq, h]
      ring
    rw [this, add_comm]

theorem exists_bound_list [Finite ι] (L : List (ι → ℝ)) : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ y ∈ L, ∀ s, y s ≤ Y := by
  have := Fintype.ofFinite ι
  induction L with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons y L ih =>
    obtain ⟨Y, hY, h⟩ := ih
    refine ⟨Y + ∑ s, |y s|, by positivity, fun z hz s => ?_⟩
    have h0 : 0 ≤ ∑ s, |y s| := by positivity
    rcases List.mem_cons.mp hz with rfl | hz
    · have := single_le_sum (f := fun s => |z s|) (fun _ _ => abs_nonneg _) (mem_univ s)
      linarith [le_abs_self (z s)]
    · linarith [h z hz s]

end Refine

variable [DecidableEq ι]

/-- The deviation of the mean from `a` on the vertex set `S` with one more vertex. -/
def residual (S : Finset ι) (i : ι) (a : ℝ) : (Finset (ι ⊕ ι) → ℂ) →ₗ[ℝ] ℝ where
  toFun p := (p (S.disjSum (insert i S))).re - a * (p (S.disjSum S)).re
  map_add' p q := by simp only [Pi.add_apply, Complex.add_re]; ring
  map_smul' c p := by
    simp only [Pi.smul_apply, Complex.smul_re, smul_eq_mul, RingHom.id_apply]
    ring

/-- The excess of the second moments over the square of the mean and a trail sum. -/
def excess (q : ι → ι → ℝ) (S : Finset ι) (i j : ι) (a : ℝ) :
    (Finset (ι ⊕ ι) → ℂ) →ₗ[ℝ] ℝ where
  toFun p := (p ((insert i S).disjSum (insert i S)) + p (S.disjSum (insert i (insert j S)))).re -
    2 * a * (p (S.disjSum (insert i S))).re - trail q j (fun T => (p (T.disjSum T)).re) S i
  map_add' p r := by
    simp only [Pi.add_apply, Complex.add_re, trail_add]
    ring
  map_smul' c p := by
    have h := trail_smul q j c (fun T => (p (T.disjSum T)).re) S i
    simp only [smul_eq_mul] at h
    simp only [Pi.smul_apply, Complex.add_re, Complex.smul_re, smul_eq_mul, RingHom.id_apply, h]
    ring

variable {q : ι → ι → ℝ} {S : Finset ι} {i j : ι}

theorem abs_residual_le (a : ℝ) {p : Finset (ι ⊕ ι) → ℂ} {B : ℝ} (hp : ∀ T, ‖p T‖ ≤ B) :
    |residual S i a p| ≤ (1 + |a|) * B := by
  have h (T) : |(p T).re| ≤ B := (Complex.abs_re_le_norm _).trans (hp T)
  change |(p (S.disjSum (insert i S))).re - a * (p (S.disjSum S)).re| ≤ _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, add_mul, one_mul]
  exact add_le_add (h _) (mul_le_mul_of_nonneg_left (h _) (abs_nonneg _))

theorem abs_excess_le (hq : ∀ s t, 0 ≤ q s t) (a : ℝ) {p : Finset (ι ⊕ ι) → ℂ} {B : ℝ}
    (hp : ∀ T, ‖p T‖ ≤ B) :
    |excess q S i j a p| ≤ (2 + 2 * |a| + trail q j (fun _ => (1:ℝ)) S i) * B := by
  have h (T) : |(p T).re| ≤ B := (Complex.abs_re_le_norm _).trans (hp T)
  have ht := abs_trail_le hq j (φ := fun T => (p (T.disjSum T)).re) (fun T => h _) S i
  change |(_ + _ : ℂ).re - _ - _| ≤ _
  rw [Complex.add_re]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) ht).trans ?_
  rw [abs_mul, abs_mul, abs_two]
  have := mul_le_mul_of_nonneg_left (h (S.disjSum (insert i S))) (by positivity : 0 ≤ 2 * |a|)
  linarith [h ((insert i S).disjSum (insert i S)), h (S.disjSum (insert i (insert j S)))]

variable [Fintype ι]

omit [Fintype ι] in
/-- The estimate for a state without cross weight. -/
theorem excess_pure_le (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) (a : ℝ) {k : ℝ} (hk : 0 < k)
    {β : ι → ℂ} {Q : ι → ι → ℂ} (hQ : ∀ s t, Q s t = Q t s) (hq : ∀ s t, ‖Q s t‖ ≤ q s t)
    (hβ : β i = β j) (hQt : ∀ t, Q i t = Q j t) {B : ℝ}
    (hB1 : ∀ T, ‖matching β Q T‖ ≤ B) :
    excess q S i j a (form β Q (blend [])) ≤ (2 / k ^ 2 + 1 / k) *
      residual S i a (form β Q (blend [])) ^ 2 + k * (a ^ 2 + 2 * B + 2 * |a| * B) := by
  have hf (T T' : Finset ι) : form β Q (blend []) (T.disjSum T') =
      conj (matching β Q T) * matching β Q T' := form_zero hQ T T'
  have hU : matching β Q (insert j S) = matching β Q (insert i S) := by
    rw [matching_insert hQ hi, matching_insert hQ hj, hβ]
    simp only [hQt]
  have hd := norm_determinant_le hQ hq hi hj hij (b := β)
  rw [hU] at hd
  have h := residual_bound (a := a) hk hd
  have ht : trail q j (fun T => (form β Q (blend []) (T.disjSum T)).re) S i =
      trail q j (fun T => ‖matching β Q T‖ ^ 2) S i := by
    congr 1
    funext T
    rw [hf, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  change (_ : ℂ).re - _ - _ ≤ _ * (_ - _) ^ 2 + _
  rw [ht, hf, hf, hf, hf]
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hk.le))
  have h1 := hB1 (insert i (insert j S))
  have h2 := mul_le_mul_of_nonneg_left (hB1 (insert i S)) (by positivity : 0 ≤ 2 * |a|)
  linarith

/-- The excess is not positive when the residual vanishes. -/
theorem excess_nonpos (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) (a : ℝ) {L : List (ι → ℝ)}
    (hL : ∀ y ∈ L, ∀ s, 0 ≤ y s) (hLt : ∀ y ∈ L, y i = y j) {β : ι → ℂ} {Q : ι → ι → ℂ}
    (hQ : ∀ s t, Q s t = Q t s) (hq : ∀ s t, ‖Q s t‖ + blend L s t ≤ q s t)
    (hβ : β i = β j) (hQt : ∀ t, Q i t = Q j t)
    (hr : residual S i a (form β Q (blend L)) = 0) :
    excess q S i j a (form β Q (blend L)) ≤ 0 := by
  have hq0 (s t) : 0 ≤ q s t := (add_nonneg (norm_nonneg _) (blend_nonneg hL s t)).trans (hq s t)
  let K := ∑ s, ∑ t, q s t
  have hK : 0 ≤ K := sum_nonneg fun s _ => sum_nonneg fun t _ => hq0 s t
  have hqK (s t) : q s t ≤ K := (single_le_sum (f := fun t => q s t) (fun t _ => hq0 s t)
    (mem_univ t)).trans (single_le_sum (f := fun s => ∑ t, q s t)
      (fun s _ => sum_nonneg fun t _ => hq0 s t) (mem_univ s))
  set N := Fintype.card (ι ⊕ ι) with hN
  let tr := trail q j (fun _ => (1:ℝ)) S i
  have htr : 0 ≤ tr := by
    have := trail_mono hq0 j (φ := fun _ => 0) (ψ := fun _ => 1) (fun _ => zero_le_one) S i
    have h0 := trail_smul q j (0:ℝ) (fun _ => (1:ℝ)) S i
    simp only [smul_eq_mul, zero_mul] at h0
    rwa [h0] at this
  let c := 2 + 2 * |a| + tr
  have hc : 0 ≤ c := by positivity
  obtain ⟨c₂, hc₂, hpow⟩ := size_pow_le_gauge (κ := ι ⊕ ι) (1 + N * K) (by positivity) N
  let W := gauge (part β)
  have hW : 0 ≤ W := gauge_nonneg _
  obtain ⟨Y, hY, hLY⟩ := exists_bound_list L
  let C := a ^ 2 * c₂ + 2 * c₂ + 2 * |a| * c₂
  have hC : 0 ≤ C := by positivity
  let X := Real.exp (L.length * ((N * Y) ^ 2 / 2)) * W
  have hX : 0 ≤ X := by positivity
  have key (k : ℝ) (hk : 0 < k) : excess q S i j a (form β Q (blend L)) ≤ X * (k * C) := by
    obtain ⟨d, hd, H⟩ := exists_descent (excess q S i j a) (residual S i a) (c := c) (K := K)
      (A := 2 / k ^ 2 + 1 / k) hc hK (by positivity) (fun p B hp => abs_excess_le hq0 a hp)
      (fun p B hp => (abs_residual_le a hp).trans (mul_le_mul_of_nonneg_right
        (by simp only [c]; linarith [abs_nonneg a]) ((norm_nonneg _).trans (hp ∅)))) i j
    have hend : ∀ (β : ι → ℂ) (Q : ι → ι → ℂ), (∀ s t, Q s t = Q t s) →
        (∀ s t, ‖Q s t‖ ≤ q s t) → β i = β j → (∀ t, Q i t = Q j t) →
          excess q S i j a (form β Q (blend [])) ≤ (2 / k ^ 2 + 1 / k) *
            residual S i a (form β Q (blend [])) ^ 2 + k * C * gauge (part β) := by
      intro β Q hQ hq hβ hQt
      let B := (1 + N * K + ∑ j, |part β j|) ^ N
      have hs0 : 0 ≤ ∑ j, |part β j| := by positivity
      have hNK : 0 ≤ N * K := by positivity
      have hB : B ≤ c₂ * gauge (part β) := hpow _
      have hB1 : 1 ≤ B := one_le_pow₀ (by linarith)
      have hb (s) : ‖β s‖ ≤ ∑ j, |part β j| := norm_mirror_le β (.inr s)
      have h1 := excess_pure_le hi hj hij a hk hQ hq hβ hQt (B := B)
        (fun T => by
          have hT : T.card ≤ N := (card_le_univ T).trans (by
            rw [hN, Fintype.card_sum]
            omega)
          exact (norm_matching_le (N := N) (D := 1 + N * K + ∑ j, |part β j|) hK hb
            (fun s t => (hq s t).trans (hqK s t)) (by linarith) (by linarith) T hT).trans
              (pow_le_pow_right₀ (by linarith) hT))
      refine h1.trans (add_le_add le_rfl ?_)
      rw [mul_assoc k C]
      refine mul_le_mul_of_nonneg_left ?_ hk.le
      have h2 : a ^ 2 ≤ a ^ 2 * B := le_mul_of_one_le_right (sq_nonneg a) hB1
      calc a ^ 2 + 2 * B + 2 * |a| * B ≤ (a ^ 2 + 2 + 2 * |a|) * B := by linarith
        _ ≤ (a ^ 2 + 2 + 2 * |a|) * (c₂ * gauge (part β)) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
        _ = C * gauge (part β) := by simp only [C]; ring
    have hE : 0 ≤ k * C := by positivity
    have hbound : ∀ᶠ m : ℕ in atTop, excess q S i j a (form β Q (blend L)) ≤
        X * (k * C + L.length * (d * Y ^ 3) / √m) := by
      have hlim : Tendsto (fun m : ℕ => Y / √m) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      filter_upwards [hlim.eventually (ge_mem_nhds one_pos), eventually_gt_atTop 0] with m hm1 hm0
      have hm' : (0:ℝ) < m := by exact_mod_cast hm0
      have hsm : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hm'
      have hss : √(m:ℝ) * √m = m := Real.mul_self_sqrt hm'.le
      have hbl : blend (refine m L) = blend L := by
        funext s t
        exact blend_refine hm0 L s t
      have h1 := H q hqK (k * C) hE hend (Y / √m) (by positivity) hm1 (refine m L)
        (fun z hz s => by
          obtain ⟨y, hy, rfl⟩ := mem_refine hz
          exact div_nonneg (hL y hy s) hsm.le)
        (fun z hz s => by
          obtain ⟨y, hy, rfl⟩ := mem_refine hz
          exact div_le_div_of_nonneg_right (hLY y hy s) hsm.le)
        (fun z hz => by
          obtain ⟨y, hy, rfl⟩ := mem_refine hz
          simp only [hLt y hy])
        β Q hQ (by rwa [hbl]) hβ hQt
      rw [hbl, hr, length_refine] at h1
      have e1 : ((L.length * m : ℕ) : ℝ) * ((N * (Y / √m)) ^ 2 / 2) =
          L.length * ((N * Y) ^ 2 / 2) := by
        push_cast
        have : (Y / √(m:ℝ)) ^ 2 = Y ^ 2 / m := by rw [div_pow, Real.sq_sqrt hm'.le]
        rw [mul_pow, this]
        field_simp
      have e2 : ((L.length * m : ℕ) : ℝ) * (d * (Y / √m) ^ 3) =
          L.length * (d * Y ^ 3) / √m := by
        push_cast
        have : (Y / √(m:ℝ)) ^ 3 = Y ^ 3 / (m * √m) := by
          rw [div_pow, pow_succ (√(m:ℝ)), sq, hss]
        rw [this]
        field_simp
      rw [e1, e2] at h1
      refine h1.trans (le_of_eq ?_)
      simp only [X, W]
      ring
    have hl : Tendsto (fun m : ℕ => X * (k * C + L.length * (d * Y ^ 3) / √m)) atTop
        (𝓝 (X * (k * C + 0))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))).const_mul X
    simpa using ge_of_tendsto hl hbound
  have hl : Tendsto (fun k : ℝ => X * (k * C)) (𝓝[>] 0) (𝓝 (X * (0 * C))) :=
    ((tendsto_id.mul_const C).const_mul X).mono_left nhdsWithin_le_nhds
  rw [zero_mul, mul_zero] at hl
  exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun k hk => key k hk)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
