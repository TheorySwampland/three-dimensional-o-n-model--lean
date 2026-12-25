module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Window

/-! The trace bound for one record of a seam, arrival/hilbert.md (4). The maxima over
the common translates are arbitrary upper bounds here. The product `l₀ e` is split by a
free parameter `lam`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open MvPolynomial Finset
open Duration (Window)

variable {S : Set Site} {A : Table} {p μ : Window} {d : ℕ → Window} {v : ℕ → ℝ}
  {Q : ℕ → ℕ → ℝ} {c : ℕ → ℕ → ℝ} {b n k D r : ℕ} {C ε lam : ℝ} {τ : ℕ → ℝ} {χ : ℕ → ℕ → ℝ}

/-- The average of a word over the translates by `μ`. -/
def blur (μ : Window) (W : Word) : Word := ∑ x ∈ μ.support, MvPolynomial.C (μ x) * move x W

theorem sum_centred (P : Window) (n : ℕ) (a : ℕ → ℝ) (d : ℕ → Window) (v : ℕ → ℝ) :
    ∑ t ∈ range n, MvPolynomial.C (a t) * centred P (d t) (v t) =
      centred P (∑ t ∈ range n, a t • d t) (pair n a v) := by
  rw [centred, anti_sum, pair, map_sum, mul_sum, sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun t _ => by rw [centred, C_mul]; ring

theorem C_cancel {s : ℝ} (hs : s ≠ 0) :
    (MvPolynomial.C s : Word) * MvPolynomial.C s⁻¹ = 1 := by
  rw [← C_mul, mul_inv_cancel₀ hs, C_1]

theorem centred_scale {s : ℝ} (hs : s ≠ 0) (p e : Window) (v : ℝ) :
    centred (s • p) (s⁻¹ • e) v = MvPolynomial.C s * centred p e v := by
  simp only [centred, leg_smul, anti_smul]
  linear_combination (MvPolynomial.C (1/2) * MvPolynomial.C s * leg p ^ 2 * anti e) * C_cancel hs

theorem single_scale {s : ℝ} (hs : s ≠ 0) (p : Window) (d : ℕ → Window) (v : ℕ → ℝ) (t : ℕ) :
    single (s • p) (fun l => s⁻¹ • d l) v t = single p d v t := by
  simp only [single, leg_smul, anti_smul]
  linear_combination (leg p * anti (d t)) * C_cancel hs

theorem mixed_scale {s : ℝ} (hs : s ≠ 0) (p : Window) (d : ℕ → Window) (v : ℕ → ℝ)
    (Q : ℕ → ℕ → ℝ) (t u : ℕ) :
    mixed (s • p) (fun l => s⁻¹ • d l) v Q t u = mixed p d v Q t u := by
  rw [mixed, single_scale hs, single_scale hs, mixed, double, double]
  simp only [leg_smul, anti_smul]
  linear_combination (MvPolynomial.C (1/2) * leg p ^ 2 * anti (d t) * anti (d u)) *
    (MvPolynomial.C s * MvPolynomial.C s⁻¹ + 1) * C_cancel hs

/-- The final numerical step. -/
theorem split_square {l t e : ℝ} (hl : 0 ≤ l) (hε : 0 < ε) (hlam : 0 < lam) (he : 0 ≤ e) :
    (C * (l + 2 * (t / √ε) + √(l * (e / ε)))) ^ 2 ≤
      3 * C ^ 2 * (l ^ 2 + 4 / ε * t ^ 2 + (lam * l ^ 2 + e ^ 2 / lam) / 2 / ε) := by
  have h1 : (t / √ε) ^ 2 = t ^ 2 / ε := by rw [div_pow, Real.sq_sqrt hε.le]
  have h2 : √(l * (e / ε)) ^ 2 = l * (e / ε) := Real.sq_sqrt (by positivity)
  have h3 : l * e ≤ (lam * l ^ 2 + e ^ 2 / lam) / 2 := by
    have h4 : (lam * l ^ 2 + e ^ 2 / lam) / 2 - l * e = (lam * l - e) ^ 2 / (2 * lam) := by
      field_simp
      ring
    have h5 : 0 ≤ (lam * l - e) ^ 2 / (2 * lam) := by positivity
    linarith
  have h4 : l * (e / ε) ≤ (lam * l ^ 2 + e ^ 2 / lam) / 2 / ε := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h3 hε.le
  set x := t / √ε
  set y := √(l * (e / ε))
  have h5 : (l + 2 * x + y) ^ 2 ≤ 3 * (l ^ 2 + (2 * x) ^ 2 + y ^ 2) := by
    nlinarith [sq_nonneg (l - 2 * x), sq_nonneg (l - y), sq_nonneg (2 * x - y)]
  have h6 : (2 * x) ^ 2 = 4 / ε * t ^ 2 := by rw [mul_pow, h1]; ring
  rw [mul_pow]
  calc C ^ 2 * (l + 2 * x + y) ^ 2 ≤ C ^ 2 * (3 * (l ^ 2 + (2 * x) ^ 2 + y ^ 2)) :=
        mul_le_mul_of_nonneg_left h5 (sq_nonneg C)
    _ ≤ C ^ 2 * (3 * (l ^ 2 + 4 / ε * t ^ 2 + (lam * l ^ 2 + e ^ 2 / lam) / 2 / ε)) := by
        rw [h6, h2]
        gcongr
    _ = _ := by ring

/-- The bound (4) for one record. -/
theorem pointwise (hA : IsNet S A ∨ ∀ W, Graded S 1 W → read A W = 0)
    (hS : (box (6 * r) : Set Site) ⊆ S) (hC : 0 ≤ C) (hD : 1 ≤ D) (hbr : b ≤ r)
    (hp : IsSource p b) (hμ : IsSource μ r) (hh : ∀ x, μ x ≤ C / (D : ℝ) ^ 3)
    (hd : ∀ t < n, (d t).support ⊆ box b) (hε : 0 < ε) (hlam : 0 < lam)
    (hQ : ∀ a, 0 ≤ form n Q a)
    (hc : ∀ s < k, ∀ s' < k, (∑ t ∈ range n, ∑ u ∈ range n, c s t * c s' u * Q t u) +
      ε * ∑ t ∈ range n, c s t * c s' t = if s = s' then 1 else 0)
    (hτ : ∀ x ∈ box r, ∀ t < n, |read A (move x (single p d v t * leg (flat D (4 * r))))| ≤ τ t)
    (hχ : ∀ x ∈ box r, ∀ t < n, ∀ u < n,
      |read A (move x (mixed p d v Q t u * leg (flat D (4 * r))))| ≤ χ t u) :
    ∑ s ∈ range k, D * read A (blur μ
        (centred p (∑ t ∈ range n, c s t • d t) (pair n (c s) v))) ^ 2 ≤
      3 * C ^ 2 * (read A (leg (flat D (2 * r))) ^ 2 + 4 / ε * ∑ t ∈ range n, τ t ^ 2 +
        (lam * read A (leg (flat D (2 * r))) ^ 2 +
          (∑ t ∈ range n, ∑ u ∈ range n, χ t u ^ 2) / lam) / 2 / ε) := by
  classical
  have hsD : 0 < √(D:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  have hsD2 : √(D:ℝ) ^ 2 = D := Real.sq_sqrt (Nat.cast_nonneg D)
  have hin {w : Window} {m : ℕ} (hw : w.support ⊆ box m) (hm : m ≤ 6 * r) :
      (w.support : Set Site) ⊆ S :=
    fun y hy => hS (box_mono hm (hw hy))
  have hμr (x) (hx : x ∈ μ.support) : x ∈ box r := hμ.support hx
  have hds (s : ℕ) : (∑ t ∈ range n, c s t • d t).support ⊆ box b := by
    refine Finsupp.support_finsetSum.trans (biUnion_subset.mpr fun t ht => ?_)
    exact Finsupp.support_smul.trans (hd t (mem_range.mp ht))
  have hτ2 : 0 ≤ ∑ t ∈ range n, τ t ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hχ2 : 0 ≤ ∑ t ∈ range n, ∑ u ∈ range n, χ t u ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rcases hA with hA | hA
  swap
  · -- a record of another charge
    refine le_trans (le_of_eq (sum_eq_zero fun s _ => ?_)) (by positivity)
    rw [hA, zero_pow two_ne_zero, mul_zero]
    refine Graded.sum _ fun x hx => Graded.scale ?_ _
    rw [move_centred]
    exact graded_centred (hin (slide_support hp.support (hμr x hx)) (by omega))
      (hin (slide_support (hds s) (hμr x hx)) (by omega))
  set P : Window := √(D:ℝ) • p with hP
  set q : Window := flat D (4 * r) with hq
  set l₀ := read A (leg (flat D (2 * r))) with hl₀
  let e : ℕ → Window := fun t => (√(D:ℝ))⁻¹ • d t
  have hP0 : 0 ≤ P := fun y => mul_nonneg hsD.le (hp.nonneg y)
  have hpn : p ≠ 0 := by
    rintro rfl
    simpa using hp.total
  have hPn : P ≠ 0 := smul_ne_zero hsD.ne' hpn
  have hPs : P.support ⊆ box b := Finsupp.support_smul.trans hp.support
  have hes (t) (ht : t < n) : (e t).support ⊆ box b := Finsupp.support_smul.trans (hd t ht)
  have hlp : 0 < l₀ := hA.leg_pos (flat_nonneg _ _) (hin (flat_support _ _) (by omega)) (flat_ne hD _)
  set T := √(∑ t ∈ range n, τ t ^ 2) with hT
  set X := √(∑ t ∈ range n, ∑ u ∈ range n, χ t u ^ 2) with hX
  have hT2 : T ^ 2 = ∑ t ∈ range n, τ t ^ 2 := Real.sq_sqrt hτ2
  have hX2 : X ^ 2 = ∑ t ∈ range n, ∑ u ∈ range n, χ t u ^ 2 := Real.sq_sqrt hχ2
  let B : ℕ → ℝ := fun t => ∑ x ∈ μ.support, μ x * read A (move x (centred P (e t) (v t)))
  have hB (a : ℕ → ℝ) : pair n a B =
      ∑ x ∈ μ.support, μ x * pair n a (fun t => read A (move x (centred P (e t) (v t)))) := by
    simp only [pair, B, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun t _ => by ring
  have hmass : ∑ x ∈ μ.support, μ x * read A (leg (slide x P)) ≤ C * l₀ := by
    have h1 := average_le hC hD hp hμ hh hbr
    have h2 : ∑ x ∈ μ.support, μ x * read A (leg (slide x P)) =
        read A (leg (∑ x ∈ μ.support, μ x • slide x P)) := by
      rw [leg_sum, map_sum]
      exact sum_congr rfl fun x _ => (read_C_mul _ _ _).symm
    rw [h2, hl₀, ← read_C_mul, ← leg_smul]
    refine hA.leg_mono h1 (hin (m := b + r) ?_ (by omega))
      (hin (Finsupp.support_smul.trans (flat_support _ _)) (by omega))
    refine Finsupp.support_finsetSum.trans (biUnion_subset.mpr fun x hx => ?_)
    exact Finsupp.support_smul.trans (slide_support hPs (hμr x hx))
  have hvec (a : ℕ → ℝ) (ha : form n Q a + ε * ∑ t ∈ range n, a t ^ 2 = 1) :
      |pair n a B| ≤ C * (l₀ + 2 * (T / √ε) + √(l₀ * (X / ε))) := by
    rw [hB]
    refine average μ.support (l := fun x => read A (leg (slide x q))) (fun x _ => hμ.nonneg x)
      (fun x hx => hA.leg_nonneg (slide_nonneg x hP0) (hin (slide_support hPs (hμr x hx)) (by omega)))
      hlp (fun x hx => ?_) hmass (by positivity) (by positivity) (fun x hx => ?_)
    · have h1 := flat_le_slide (D := D) (r := 2 * r) (hμr x hx)
      refine hA.leg_mono (h1.trans fun y => ?_) (hin (flat_support _ _) (by omega))
        (hin (slide_support (flat_support _ _) (hμr x hx)) (by omega))
      rw [slide_apply, slide_apply, hq, flat_apply, flat_apply]
      split_ifs with h2 h3
      · exact le_rfl
      · exact absurd (box_mono (by omega) h2) h3
      · positivity
      · exact le_rfl
    · have hqs := hin (slide_support (flat_support D (4 * r)) (hμr x hx)) (by omega)
      have h1 := hA.combination (n := n) (d := fun t => slide x (e t)) (slide_nonneg x hP0)
        (slide_nonneg x (flat_nonneg D (4 * r))) (slide_ne x hPn) (slide_ne x (flat_ne hD _))
        (hin (slide_support hPs (hμr x hx)) (by omega)) hqs
        (fun t ht => hin (slide_support (hes t ht) (hμr x hx)) (by omega)) v a Q
      simp only [← move_centred, ← move_single (d := e), ← move_mixed (d := e)] at h1
      refine ellipsoid (S := Q)
        (E := fun t u => read A (move x (mixed P e v Q t u * leg q)))
        (T := fun t => read A (move x (single P e v t * leg q)))
        (hA.leg_nonneg (slide_nonneg x hP0) (hin (slide_support hPs (hμr x hx)) (by omega)))
        (hA.leg_pos (slide_nonneg x (flat_nonneg D _)) hqs (slide_ne x (flat_ne hD _))) hε (hQ a) ha
        (fun h => absurd h (hA.leg_pos (slide_nonneg x hP0)
          (hin (slide_support hPs (hμr x hx)) (by omega)) (slide_ne x hPn)).ne') h1
        (Real.sqrt_nonneg _) ?_ (Real.sqrt_nonneg _) ?_
      · rw [hT2]
        refine sum_le_sum fun t ht => ?_
        rw [single_scale hsD.ne']
        exact sq_le_sq' (abs_le.mp (hτ x (hμr x hx) t (mem_range.mp ht))).1
          (abs_le.mp (hτ x (hμr x hx) t (mem_range.mp ht))).2
      · rw [hX2]
        refine sum_le_sum fun t ht => sum_le_sum fun u hu => ?_
        rw [mixed_scale hsD.ne']
        have := abs_le.mp (hχ x (hμr x hx) t (mem_range.mp ht) u (mem_range.mp hu))
        exact sq_le_sq' this.1 this.2
  have hfin := trace hc hvec
  have hread (s : ℕ) : pair n (c s) B = √(D:ℝ) * read A (blur μ
      (centred p (∑ t ∈ range n, c s t • d t) (pair n (c s) v))) := by
    rw [hB, blur, map_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have h1 : ∑ t ∈ range n, MvPolynomial.C (c s t) * move x (centred P (e t) (v t)) =
        MvPolynomial.C √(D:ℝ) *
          move x (centred p (∑ t ∈ range n, c s t • d t) (pair n (c s) v)) := by
      rw [← sum_centred, map_sum, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [centred_scale hsD.ne', map_mul, map_mul, move_C, move_C]
      ring
    rw [pair_read, h1, read_C_mul, read_C_mul]
    ring
  rw [sum_congr rfl fun s _ => show (D:ℝ) * read A (blur μ
      (centred p (∑ t ∈ range n, c s t • d t) (pair n (c s) v))) ^ 2 = pair n (c s) B ^ 2 by
    rw [hread, mul_pow, hsD2], ← hT2, ← hX2]
  exact hfin.trans (split_square hlp.le hε hlam (Real.sqrt_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
end
