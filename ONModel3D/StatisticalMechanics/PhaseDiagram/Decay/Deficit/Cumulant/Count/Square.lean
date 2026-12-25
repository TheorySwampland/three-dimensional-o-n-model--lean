module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Class

/-! The sum of the squares of a joint cumulant of order at least four over a cube of the size of
the record, corollaries 2 and 5 of research/phase-diagram/work/deficit-merge.md. The positions are
divided into dyadic diameters and cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset MeasureTheory
open Model

/-- The dyadic term: the diameters `R / q` have a negative power of `q`. -/
theorem dyadic_term {ρ R b w u θ κ q : ℝ} {d : ℕ} (hd : 4 ≤ d) (hρ : ρ ≤ 1.0001) (hR : 0 < R)
    (hb : 0 < b) (hw : 0 < w) (hu : 0 < u) (hθ : 0 ≤ θ) (hθ1 : θ ≤ d / 8) (hκ : κ = 1 / 20000)
    (hq : 1 ≤ q) : q ^ 3 * ((b * (R / (R / q)) ^ ρ) ^ (2 * d) *
      (min 1 (w * R / (R / q)) ^ θ * min 1 (u * R / (R / q)) ^ κ) * (R / q) ^ (3 * d)) ≤
        (R ^ 3 * b ^ 2) ^ d * (w ^ (θ / 10) * u ^ κ) * q ^ (-(1/2) : ℝ) := by
  have hq0 : 0 < q := by linarith
  have hκ0 : 0 < κ := by rw [hκ]; norm_num
  have e1 : R / (R / q) = q := by field_simp
  have e2 (v : ℝ) : v * R / (R / q) = v * q := by field_simp
  rw [e1, e2, e2]
  have h1 (v p p' : ℝ) (hv : 0 < v) (hp : 0 ≤ p') (hpp : p' ≤ p) :
      min 1 (v * q) ^ p ≤ v ^ p' * q ^ p' := by
    rw [← Real.mul_rpow hv.le hq0.le]
    have h2 : 0 < min 1 (v * q) := lt_min one_pos (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_ge h2 (min_le_left _ _) hpp).trans
      (Real.rpow_le_rpow h2.le (min_le_right _ _) hp)
  have h3 := h1 w θ (θ / 10) hw (by positivity) (by linarith)
  have h4 := h1 u κ κ hu hκ0.le le_rfl
  have e3 : q ^ 3 * ((b * q ^ ρ) ^ (2 * d) * ((w ^ (θ / 10) * q ^ (θ / 10)) * (u ^ κ * q ^ κ)) *
      (R / q) ^ (3 * d)) = (R ^ 3 * b ^ 2) ^ d * (w ^ (θ / 10) * u ^ κ) *
        q ^ (3 + 2 * ρ * d + θ / 10 + κ - 3 * d) := by
    have e4 : q ^ (3 + 2 * ρ * d + θ / 10 + κ - 3 * d) =
        q ^ 3 * (q ^ ρ) ^ (2 * d) * q ^ (θ / 10) * q ^ κ / q ^ (3 * d) := by
      rw [Real.rpow_sub hq0, Real.rpow_add hq0, Real.rpow_add hq0, Real.rpow_add hq0,
        show (3:ℝ) * d = ((3 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        ← Real.rpow_natCast (q ^ ρ), ← Real.rpow_mul hq0.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
        Real.rpow_natCast]
      congr 5; push_cast; ring
    rw [e4, div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    field_simp
  calc _ ≤ q ^ 3 * ((b * q ^ ρ) ^ (2 * d) * ((w ^ (θ / 10) * q ^ (θ / 10)) * (u ^ κ * q ^ κ)) *
        (R / q) ^ (3 * d)) := by
        have h5 : 0 ≤ min 1 (u * q) ^ κ := Real.rpow_nonneg (by positivity) _
        gcongr
    _ ≤ _ := by
        rw [e3]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq ?_) (by positivity)
        have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
        have h6 : ρ * d ≤ 1.0001 * d := mul_le_mul_of_nonneg_right hρ (by linarith)
        rw [hκ]
        nlinarith

theorem geometric_half (K : ℕ) : ∑ k ∈ range K, ((2:ℝ) ^ k) ^ (-(1/2) : ℝ) ≤ 4 := by
  have e (k : ℕ) : ((2:ℝ) ^ k) ^ (-(1/2) : ℝ) = ((2:ℝ) ^ (-(1/2) : ℝ)) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_mul two_pos.le, mul_comm]
  simp only [e]
  set r := (2:ℝ) ^ (-(1/2) : ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 3/4 := by
    have h1 : r ^ 2 = 1/2 := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      norm_num [Real.rpow_neg_one]
    nlinarith
  rw [geom_sum_eq (by linarith), div_le_iff_of_neg (by linarith)]
  have : 0 < r ^ K := by positivity
  linarith

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

open scoped Classical in
/-- The sum of the squares over all positions in the cube of the record. -/
theorem kernel_square (h : Setting β ν i j) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ (n₀ : ℕ) (C : ℝ), 1 ≤ n₀ ∧ 1 ≤ C ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R → IsRecord (double i j ν) ρ C₀ R →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 4 ≤ Fintype.card ι → Fintype.card ι ≤ n →
        ∀ (T : Finset ι) (a : ι) (t : ℝ) (w u : ℝ), 1 / R ≤ w → 1 / R ≤ u →
          ∀ X : Finset (ι → Site), (∀ x ∈ X, ∀ k c, |(x k c : ℝ)| ≤ R) →
            (∀ x ∈ X, ∀ k ∉ T, 0 < x k 0 ∧ (x k 0 : ℝ) ≤ w * R) →
              (∀ x ∈ X, t < x a 0 ∧ (x a 0 : ℝ) ≤ t + u * R) →
                ∑ x ∈ X, kernel i j ν x ^ 2 ≤ 256 * (C * n) ^ (3006 * Fintype.card ι) *
                  (unit i j ν R ^ Fintype.card ι * (w ^ (thin ι T / 10) * u ^ (1/20000 : ℝ))) := by
  obtain ⟨n₀, C, hn₀, hC, hcl⟩ := class_sum h hρ0 hρ C₀
  refine ⟨max n₀ 2, C, by omega, hC, ?_⟩
  intro n hn R hR hrec ι _ _ h4 hdn T a t w u hw hu X hbox hlay hband
  set d := Fintype.card ι
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (le_max_right n₀ 2).trans hn
  have hb : 0 < double i j ν R := (Growth.profile h.state h.ne).double_pos R
  let K := Nat.log 2 R
  have hK1 : (2:ℝ) ^ K ≤ R := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hK2 : (R:ℝ) < 2 ^ (K+1) := by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two R
  let P (x : ι → Site) (k : ℕ) : Prop := ∀ l m c, |(x l c : ℝ) - x m c| ≤ 2 * (R / 2 ^ k)
  let Q (x : ι → Site) (k : ℕ) : Prop := P x k ∧ (k < K → ∃ l m c, R / 2 ^ k < |(x l c : ℝ) - x m c|)
  have hQ (x) (hx : x ∈ X) : ∃ k ∈ range (K+1), Q x k := by
    have h0 : P x 0 := fun l m c => by
      have h1 := abs_le.1 (hbox x hx l c)
      have h2 := abs_le.1 (hbox x hx m c)
      rw [pow_zero, div_one]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    let k := Nat.findGreatest (P x) K
    have hk : P x k := Nat.findGreatest_spec (Nat.zero_le K) h0
    have hkK : k ≤ K := Nat.findGreatest_le K
    refine ⟨k, mem_range.2 (by omega), hk, fun hlt => ?_⟩
    have h1 := Nat.findGreatest_is_greatest (P := P x) (n := K) (Nat.lt_succ_self k) hlt
    simp only [P] at h1
    push Not at h1
    obtain ⟨l, m, c, h2⟩ := h1
    refine ⟨l, m, c, lt_of_eq_of_lt ?_ h2⟩
    rw [Nat.succ_eq_add_one, pow_succ]; field_simp
  let side (k : ℕ) : ℕ := ⌈(R:ℝ) / 2 ^ k⌉₊
  let cell (k : ℕ) (x : ι → Site) : Site := fun c => x a c / (side k : ℤ)
  let G (k : ℕ) : Finset Site := Fintype.piFinset fun _ => Icc (-(2 ^ k : ℤ)) (2 ^ k)
  have hq (k : ℕ) : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hLk (k) (hk : k ∈ range (K+1)) : 1 ≤ (R:ℝ) / 2 ^ k := by
    rw [one_le_div (by positivity)]
    exact (pow_le_pow_right₀ one_le_two (by have := mem_range.1 hk; omega)).trans hK1
  have hside (k) : (R:ℝ) / 2 ^ k ≤ side k := Nat.le_ceil _
  have hside2 (k) (hk : k ∈ range (K+1)) : (side k : ℝ) ≤ 2 * (R / 2 ^ k) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (R:ℝ) / 2 ^ k)).le
    linarith [hLk k hk]
  have hside0 (k) (hk : k ∈ range (K+1)) : 0 < (side k : ℤ) := by
    have h1 := (hLk k hk).trans (hside k)
    have : (0:ℝ) < side k := by linarith
    exact_mod_cast this
  have hcell (x) (hx : x ∈ X) (k) (hk : k ∈ range (K+1)) : cell k x ∈ G k := by
    refine Fintype.mem_piFinset.2 fun c => mem_Icc.2 ?_
    have h1 := abs_le.1 (hbox x hx a c)
    have h2 : (R:ℤ) ≤ 2 ^ k * side k := by
      have h3 := hside k
      rw [div_le_iff₀ (by positivity)] at h3
      have : (R:ℝ) ≤ ((2 ^ k * side k : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h3 : -(R:ℤ) ≤ x a c := by exact_mod_cast h1.1
    have h4 : x a c ≤ (R:ℤ) := by exact_mod_cast h1.2
    have h5 := hside0 k hk
    constructor
    · change _ ≤ x a c / (side k : ℤ)
      rw [Int.le_ediv_iff_mul_le h5]; nlinarith
    · change x a c / (side k : ℤ) ≤ _
      refine Int.ediv_le_of_le_mul h5 ?_
      linarith
  have hG (k) : (#(G k) : ℝ) ≤ 27 * (2 ^ k) ^ 3 := by
    have e : #(G k) = (2 * 2 ^ k + 1) ^ 3 := by
      rw [Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Fintype.card_fin]
      congr 1; have : (0:ℤ) ≤ 2 ^ k := by positivity
      zify; rw [Int.toNat_of_nonneg (by linarith)]; ring
    rw [e]; push_cast
    calc (2 * (2:ℝ) ^ k + 1) ^ 3 ≤ (3 * 2 ^ k) ^ 3 := by gcongr; linarith [hq k]
      _ = _ := by ring
  have hf (x : ι → Site) : 0 ≤ kernel i j ν x ^ 2 := sq_nonneg _
  set A := (C * n) ^ (3006 * d) with hA
  have hA0 : 0 ≤ A := by positivity
  have hone (k) (hk : k ∈ range (K+1)) (o : Site) :
      ∑ x ∈ X.filter fun x => Q x k ∧ cell k x = o, kernel i j ν x ^ 2 ≤
        A * (double i j ν R * (R / (R / 2 ^ k)) ^ ρ) ^ (2 * d) *
          (min 1 (w * R / (R / 2 ^ k)) ^ thin ι T * min 1 (u * R / (R / 2 ^ k)) ^ (1/20000 : ℝ)) *
            (R / 2 ^ k) ^ (3 * d) := by
    have h1w : 1 ≤ w * R := by rwa [div_le_iff₀ hR0] at hw
    have h1u : 1 ≤ u * R := by rwa [div_le_iff₀ hR0] at hu
    refine hcl n ((le_max_left _ _).trans hn) R hR hrec (R / 2 ^ k) (hLk k hk)
      (div_le_self hR0.le (hq k)) ι (by omega) hdn T a ![0, t] (w * R) (u * R) h1w h1u
      (fun c => o c * side k) _ (fun x hx l c => ?_) (fun x hx l hl => ?_) (fun x hx => ?_)
      fun hL x hx => ?_
    · obtain ⟨hxX, hxQ, rfl⟩ := mem_filter.1 hx
      have h1 := abs_le.1 (hxQ.1 l a c)
      have h2 := Int.emod_nonneg (x a c) (hside0 k hk).ne'
      have h3 := Int.emod_lt_of_pos (x a c) (hside0 k hk)
      have h5 : x a c / (side k : ℤ) * side k + x a c % (side k : ℤ) = x a c := by
        rw [mul_comm]; exact Int.mul_ediv_add_emod _ _
      have h6 := hside2 k hk
      have e : (x a c : ℝ) - ((x a c / (side k : ℤ) * side k : ℤ) : ℝ) = ((x a c % (side k : ℤ) : ℤ) : ℝ) := by
        rw [← Int.cast_sub]; congr 1; linarith
      have h7 : (0:ℝ) ≤ ((x a c % (side k : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
      have h8 : ((x a c % (side k : ℤ) : ℤ) : ℝ) ≤ side k := by exact_mod_cast h3.le
      change |(x l c : ℝ) - ((x a c / (side k : ℤ) * side k : ℤ) : ℝ)| ≤ _
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have := hlay x (mem_filter.1 hx).1 l hl
      simpa using this
    · simpa using hband x (mem_filter.1 hx).1
    · obtain ⟨hxX, hxQ, -⟩ := mem_filter.1 hx
      refine hxQ.2 ?_
      by_contra hn'
      have hkK : k = K := by have := mem_range.1 hk; omega
      have h1 : (R:ℝ) / 2 ^ k < 2 := by
        rw [hkK, div_lt_iff₀ (by positivity)]; rw [pow_succ] at hK2; linarith
      have h2 : (2:ℝ) ≤ (n:ℝ) ^ 20 := hn2.trans (le_self_pow₀ (by linarith) (by norm_num))
      linarith
  have hth0 : 0 ≤ thin ι T := thin_nonneg T
  have hth1 : thin ι T ≤ d / 8 := by
    rw [thin_many T h4]
    exact max_le (by positivity) (by
      have : (0:ℝ) ≤ #T := Nat.cast_nonneg _
      linarith)
  set F := unit i j ν R ^ d * (w ^ (thin ι T / 10) * u ^ (1/20000 : ℝ))
  have hF : 0 ≤ F := by
    have : 0 ≤ unit i j ν R := by unfold unit; positivity
    positivity
  calc ∑ x ∈ X, kernel i j ν x ^ 2 ≤ ∑ x ∈ X, ∑ k ∈ range (K+1), if Q x k then
        kernel i j ν x ^ 2 else 0 := sum_le_sum fun x hx => by
        obtain ⟨k, hk, hxk⟩ := hQ x hx
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun k => if Q x k then
          kernel i j ν x ^ 2 else 0) (fun k _ => by split_ifs; exacts [hf x, le_rfl]) hk)
        rw [ite_eq_left hxk]
    _ = ∑ k ∈ range (K+1), ∑ x ∈ X.filter fun x => Q x k, kernel i j ν x ^ 2 := by
        rw [sum_comm]; exact sum_congr rfl fun k _ => (sum_filter _ _).symm
    _ = ∑ k ∈ range (K+1), ∑ o ∈ G k, ∑ x ∈ X.filter fun x => Q x k ∧ cell k x = o,
          kernel i j ν x ^ 2 := sum_congr rfl fun k hk => by
        rw [← sum_fiberwise_of_maps_to (g := cell k) (t := G k)
          fun x hx => hcell x (mem_filter.1 hx).1 k hk]
        exact sum_congr rfl fun o _ => by rw [filter_filter]
    _ ≤ ∑ k ∈ range (K+1), 27 * A * F * ((2:ℝ) ^ k) ^ (-(1/2) : ℝ) := sum_le_sum fun k hk => by
        refine (sum_le_sum fun o _ => hone k hk o).trans ?_
        rw [sum_const, nsmul_eq_mul]
        have h1 := dyadic_term (κ := 1/20000) h4 hρ hR0 hb hw0 hu0 hth0 hth1 rfl (hq k)
        have h2 : 0 ≤ A * (double i j ν R * (R / (R / 2 ^ k)) ^ ρ) ^ (2 * d) *
          (min 1 (w * R / (R / 2 ^ k)) ^ thin ι T * min 1 (u * R / (R / 2 ^ k)) ^ (1/20000 : ℝ)) *
            (R / 2 ^ k) ^ (3 * d) := by
          have a1 : 0 ≤ min 1 (w * R / (R / 2 ^ k)) ^ thin ι T := Real.rpow_nonneg (by positivity) _
          have a2 : 0 ≤ min 1 (u * R / (R / 2 ^ k)) ^ (1/20000 : ℝ) :=
            Real.rpow_nonneg (by positivity) _
          positivity
        refine (mul_le_mul_of_nonneg_right (hG k) h2).trans ?_
        calc _ = 27 * A * (((2:ℝ) ^ k) ^ 3 * ((double i j ν R * (R / (R / 2 ^ k)) ^ ρ) ^ (2 * d) *
              (min 1 (w * R / (R / 2 ^ k)) ^ thin ι T *
                min 1 (u * R / (R / 2 ^ k)) ^ (1/20000 : ℝ)) * (R / 2 ^ k) ^ (3 * d))) := by ring
          _ ≤ 27 * A * (F * ((2:ℝ) ^ k) ^ (-(1/2) : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (h1.trans (le_of_eq ?_)) (by positivity)
              rfl
          _ = _ := by ring
    _ ≤ 27 * A * F * 4 := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (geometric_half _) (by positivity)
    _ ≤ 256 * A * F := by nlinarith [mul_nonneg hA0 hF]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
