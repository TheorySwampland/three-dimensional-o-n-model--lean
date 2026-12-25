module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Descent
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Reading
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Mean
import Mathlib.Tactic

/-! The covariance of two slots of a vector state is at most its trail sum,
dimer-hit/color-wick.md, lines 116–205. The steps are refined until the cubic
errors vanish, and the residual of the mean stays small along the descent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open Finset Function Filter FixedCenter.Large.Wick
open scoped ComplexConjugate Topology

variable {τ κ : Type*} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {S : Finset τ} {i j : τ} {u : τ → κ → ℝ}

omit [Nonempty κ] [Fintype τ] [DecidableEq κ] in
theorem state_pure {β : τ → κ → ℂ} {D : τ → τ → κ → κ → ℂ} (hD : ∀ a b k l, D a b k l = D b a l k)
    (σ : τ → κ → ℤˣ) (T T' : Finset τ) :
    state (reading S u) β D (fun _ _ _ => 0) σ (T.disjSum T') =
      conj (polynomial β D T (fill S σ (lifted u))) * polynomial β D T' (fill S σ (lifted u)) := by
  rw [state, lifted_reading]
  simp only [Complex.ofReal_zero, zero_add]
  exact form_zero (lift_comm hD _) T T'

/-- The estimate for a vector state without cross weight. -/
theorem surplus_pure_le (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) (hu : ∀ a k, |u a k| ≤ 1) (c : ℝ)
    {q : τ → τ → ℝ} (hq0 : ∀ a b, 0 ≤ q a b) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ k : ℝ, 0 < k → ∀ (β : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ),
      Fits (reading S u) q K D (fun _ _ => 0) →
        surplus q S i j c (state (reading S u) β D fun _ _ _ => 0) ≤
          1 / k ^ 3 * residue S i c (state (reading S u) β D fun _ _ _ => 0) ^ 2 +
            k * C * FixedCenter.Large.Wick.gauge (coordinate β)) := by
  set n₀ : ℝ := ((Fintype.card κ : ℕ) : ℝ) with hn₀
  have hn1 : 1 ≤ n₀ := by
    rw [hn₀]
    exact_mod_cast Fintype.card_pos
  set N := Fintype.card τ with hN
  let K' := (n₀ * n₀) ^ 2 * K
  have hK' : 0 ≤ K' := by positivity
  obtain ⟨c₂, hc₂, hpow⟩ := size_pow_le_gauge (κ := (τ × κ) ⊕ (τ × κ)) (1 + N * K') (by positivity)
    (N * 2)
  let C := (1 + 2 + 2 * |c|) * ((n₀ ^ N) ^ 2 * c₂)
  refine ⟨C, by positivity, fun k hk β D hF => ?_⟩
  let s := ∑ t, |coordinate β t|
  have hs : 0 ≤ s := by positivity
  let B := n₀ ^ N * (1 + N * K' + s) ^ N
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn1)
    (one_le_pow₀ (by have : 0 ≤ (N:ℝ) * K' := by positivity
                     linarith))
  have hBB : B ≤ B ^ 2 := by nlinarith
  have hB2 : B ^ 2 ≤ (n₀ ^ N) ^ 2 * c₂ * FixedCenter.Large.Wick.gauge (coordinate β) := by
    simp only [B]
    rw [mul_pow, ← pow_mul (1 + N * K' + s), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpow _) (by positivity)
  have hbound : ∀ η : τ → κ → ℂ, (∀ a l, ‖η a l‖ ≤ n₀) → ∀ T, ‖polynomial β D T η‖ ≤ B := by
    intro η hη T
    have h0 : 0 ≤ n₀ := zero_le_one.trans hn1
    have h1 : 1 + N * K' + n₀ * s ≤ n₀ * (1 + N * K' + s) := by
      have : 0 ≤ (n₀ - 1) * (1 + N * K') := mul_nonneg (by linarith) (by positivity)
      linarith
    have h3 : 0 ≤ N * K' := by positivity
    have h4 : 0 ≤ n₀ * s := mul_nonneg h0 hs
    have h2 := norm_matching_le (N := N) (B := n₀ * s) (M := K') (D := n₀ * (1 + N * K' + s)) hK'
      (norm_pull_le (β := β) h0 hη)
      (fun a b => norm_lift_le h0 hη fun k l => by simpa using hF.entry a b k l)
      (by linarith) (by linarith) T (card_le_univ T)
    exact h2.trans ((pow_le_pow_right₀ (by linarith) (card_le_univ T)).trans_eq (mul_pow _ _ _))
  have hu' : ∀ a l, ‖lifted u a l‖ ≤ n₀ := fun a l => by
    rw [lifted, Complex.norm_real]
    exact (hu a l).trans hn1
  have key := trace_gain_le (β := β) hF.symm hi hj hij c hk hbound S subset_rfl (lifted u) hu'
  have hsp (a b : τ) : spread D S (lifted u) a b = rms (reading S u) D a b := by
    simp only [spread, trace, rms, lifted_reading]
  have ht : trail (spread D S (lifted u)) j (weight β D S (lifted u)) S i ≤
      trail q j (weight β D S (lifted u)) S i := by
    have h0 : ∀ T, 0 ≤ weight β D S (lifted u) T := fun T => trace_nonneg fun _ => sq_nonneg _
    rw [trail_congr_weight (q' := fun a b => if a = b then 0 else spread D S (lifted u) a b)
      hi hj hij (fun a _ b _ hab => by rw [ite_eq_right hab]) fun _ _ => rfl]
    refine trail_mono_weight (fun a b => ?_) (fun a b => ?_) j h0 S i
    · split_ifs
      exacts [le_rfl, Real.sqrt_nonneg _]
    · split_ifs with hab
      · exact hq0 a b
      · rw [hsp]
        simpa using hF.mean a b hab
  have e1 : surplus q S i j c (state (reading S u) β D fun _ _ _ => 0) =
      trace S (gain β D S i j c) (lifted u) - trail q j (weight β D S (lifted u)) S i := by
    change avg _ - trail q j _ S i = _
    simp only [state_pure hF.symm]
    congr 1
    congr 1
    funext T
    refine congrArg avg (funext fun σ => ?_)
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have e2 : residue S i c (state (reading S u) β D fun _ _ _ => 0) =
      trace S (drift β D S i c) (lifted u) := by
    change avg _ = _
    simp only [state_pure hF.symm]
    rfl
  rw [e1, e2]
  have h3 : k * (B ^ 2 + 2 * B + 2 * |c| * B) ≤
      k * C * FixedCenter.Large.Wick.gauge (coordinate β) := by
    rw [mul_assoc k C]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    calc B ^ 2 + 2 * B + 2 * |c| * B ≤ (1 + 2 + 2 * |c|) * B ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hBB (abs_nonneg c)]
      _ ≤ (1 + 2 + 2 * |c|) * ((n₀ ^ N) ^ 2 * c₂ * FixedCenter.Large.Wick.gauge (coordinate β)) :=
          mul_le_mul_of_nonneg_left hB2 (by positivity)
      _ = _ := by simp only [C]; ring
  linarith

/-- A functional of the states is not positive when the residual `ρ` vanishes, provided the
states without cross weight satisfy the estimate with the square of `ρ`. A relation `V` as in
`exists_descent_of` may be used. -/
theorem nonpos_of_pure (V : (τ → κ → ℂ) → (τ → τ → κ → κ → ℂ) → Prop) (G : (τ → ℝ) → Prop)
    (hV : ∀ y, G y → ∀ (f : κ → ℝ) (g : ℝ) (e : ℂ) β D, V β D →
      V (fun a k => β a k + g * (e * ((y a * f k : ℝ) : ℂ))) fun a b k l => D a b k l +
        (1 - e ^ 2) * (((y a * f k : ℝ) : ℂ) * ((y b * f l : ℝ) : ℂ)))
    (hu : ∀ a k, |u a k| ≤ 1) (hu2 : ∀ a, ∑ k, u a k ^ 2 ≤ 1)
    (Λ ρ : ((τ → κ → ℤˣ) → Finset (τ ⊕ τ) → ℂ) →ₗ[ℝ] ℝ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hΛ : ∀ p B, (∀ σ T, ‖p σ T‖ ≤ B) → |Λ p| ≤ c₀ * B)
    (hρ : ∀ p B, (∀ σ T, ‖p σ T‖ ≤ B) → |ρ p| ≤ c₀ * B)
    {L : List (τ → ℝ)} (hL : ∀ y ∈ L, ∀ a, 0 ≤ y a) (hG : ∀ y ∈ L, ∀ m : ℕ, G fun s => y s / √m)
    (hp : ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 0 < k → ∀ (β : τ → κ → ℂ)
      (D : τ → τ → κ → κ → ℂ), V β D →
        Fits (reading S u) (fun a b => 2 * blend L a b) K D (fun _ _ => 0) →
          Λ (state (reading S u) β D fun _ _ _ => 0) ≤
            1 / k ^ 3 * ρ (state (reading S u) β D fun _ _ _ => 0) ^ 2 +
              k * C * FixedCenter.Large.Wick.gauge (coordinate β))
    (β : τ → κ → ℂ) (hβ : V β fun _ _ _ _ => 0)
    (hr : ρ (state (reading S u) β (fun _ _ _ _ => 0) (cross (reading S u) L)) = 0) :
    Λ (state (reading S u) β (fun _ _ _ _ => 0) (cross (reading S u) L)) ≤ 0 := by
  let q : τ → τ → ℝ := fun a b => 2 * blend L a b
  have hq0 (a b) : 0 ≤ q a b := mul_nonneg zero_le_two (blend_nonneg hL a b)
  let K := ∑ a, ∑ b, q a b
  have hK : 0 ≤ K := sum_nonneg fun a _ => sum_nonneg fun b _ => hq0 a b
  have hqK (a b) : q a b ≤ K := (single_le_sum (f := fun b => q a b) (fun b _ => hq0 a b)
    (mem_univ b)).trans (single_le_sum (f := fun a => ∑ b, q a b)
      (fun a _ => sum_nonneg fun b _ => hq0 a b) (mem_univ a))
  have hfits : Fits (reading S u) q K (fun _ _ _ _ => (0:ℂ)) (blend L) := by
    refine ⟨fun _ _ _ _ => rfl, fun a b _ => ?_, fun a b _ _ => ?_⟩
    · simp [rms, lift, avg_const, q]
    · simpa using hqK a b
  set M : ℝ := ((Fintype.card κ : ℕ) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  set N : ℝ := ((Fintype.card ((τ × κ) ⊕ (τ × κ)) : ℕ) : ℝ) with hN
  let W := FixedCenter.Large.Wick.gauge (coordinate β)
  have hW : 0 ≤ W := gauge_nonneg _
  obtain ⟨C, hC, hpure⟩ := hp K hK
  obtain ⟨Y₀, hY₀, hLY₀⟩ := exists_bound_list L
  let Y := Y₀ * (M + 1)
  have hY : 0 ≤ Y := by positivity
  let l : ℝ := L.length * M
  have hl : 0 ≤ l := by positivity
  let X := Real.exp (l * ((N * Y) ^ 2 / 2)) * W
  have hX : 0 ≤ X := by positivity
  let p := state (reading S u) β (fun _ _ _ _ => 0) (cross (reading S u) L)
  have key (k : ℝ) (hk : 0 < k) : Λ p ≤ X * (k * C) := by
    obtain ⟨d, hd, H⟩ := exists_descent_of V G hV (reading S u) Λ ρ
      (c := c₀) (K := K) (A := 1 / k ^ 3) hc₀ hK (by positivity) hΛ hρ
      (abs_reading_le hu) (fun a b hab f hf => reading_square_le hu2 hab hf)
    have hE : 0 ≤ k * C := by positivity
    have hbound : ∀ᶠ m : ℕ in atTop, Λ p ≤ X * (k * C + l * (d * Y ^ 3) / √m) := by
      have hlim : Tendsto (fun m : ℕ => Y / √m) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      filter_upwards [hlim.eventually (ge_mem_nhds one_pos), eventually_gt_atTop 0] with m hm1 hm0
      have hm' : (0:ℝ) < m := by exact_mod_cast hm0
      have hsm : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hm'
      have hss : √(m:ℝ) * √m = m := Real.mul_self_sqrt hm'.le
      have hbl : blend (refine m L) = blend L := by
        funext s t
        exact blend_refine hm0 L s t
      have hcr : cross (reading S u) (refine m L) = cross (reading S u) L := by
        funext σ a b
        simp only [cross, hbl]
      have h1 := H q (k * C) hE (hpure k hk) (Y / √m) (by positivity) hm1 (refine m L)
        (fun z hz s => by
          obtain ⟨y, hy, rfl⟩ := mem_refine hz
          exact div_nonneg (hL y hy s) hsm.le)
        (fun z hz s => by
          obtain ⟨y, hy, rfl⟩ := mem_refine hz
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hLY₀ y hy s)
            (by positivity)) hsm.le)
        (fun z hz => by
          obtain ⟨y, hy, rfl⟩ := mem_refine hz
          exact hG y hy m)
        β (fun _ _ _ _ => 0) hβ (by rwa [hbl])
      rw [hcr, hr, length_refine] at h1
      have e1 : ((L.length * m * Fintype.card κ : ℕ) : ℝ) * ((N * (Y / √m)) ^ 2 / 2) =
          l * ((N * Y) ^ 2 / 2) := by
        push_cast
        have : (Y / √(m:ℝ)) ^ 2 = Y ^ 2 / m := by rw [div_pow, Real.sq_sqrt hm'.le]
        rw [mul_pow, this]
        simp only [l, hM]
        field_simp
      have e2 : ((L.length * m * Fintype.card κ : ℕ) : ℝ) * (d * (Y / √m) ^ 3) =
          l * (d * Y ^ 3) / √m := by
        push_cast
        have : (Y / √(m:ℝ)) ^ 3 = Y ^ 3 / (m * √m) := by
          rw [div_pow, pow_succ (√(m:ℝ)), sq, hss]
        rw [this]
        simp only [l, hM]
        field_simp
      rw [e1, e2] at h1
      refine h1.trans (le_of_eq ?_)
      simp only [X, W]
      ring
    have hl' : Tendsto (fun m : ℕ => X * (k * C + l * (d * Y ^ 3) / √m)) atTop
        (𝓝 (X * (k * C + 0))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))).const_mul X
    simpa using ge_of_tendsto hl' hbound
  have hl' : Tendsto (fun k : ℝ => X * (k * C)) (𝓝[>] 0) (𝓝 (X * (0 * C))) :=
    ((tendsto_id.mul_const C).const_mul X).mono_left nhdsWithin_le_nhds
  rw [zero_mul, mul_zero] at hl'
  exact ge_of_tendsto hl' (eventually_mem_nhdsWithin.mono fun k hk => key k hk)

/-- The surplus is not positive when the residue vanishes. -/
theorem surplus_nonpos (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) (hu : ∀ a k, |u a k| ≤ 1)
    (hu2 : ∀ a, ∑ k, u a k ^ 2 ≤ 1) (c : ℝ) {L : List (τ → ℝ)} (hL : ∀ y ∈ L, ∀ a, 0 ≤ y a)
    (β : τ → κ → ℂ)
    (hr : residue S i c (state (reading S u) β (fun _ _ _ _ => 0) (cross (reading S u) L)) = 0) :
    surplus (fun a b => 2 * blend L a b) S i j c
      (state (reading S u) β (fun _ _ _ _ => 0) (cross (reading S u) L)) ≤ 0 := by
  have hq0 (a b) : 0 ≤ 2 * blend L a b := mul_nonneg zero_le_two (blend_nonneg hL a b)
  let tr := trail (fun a b => 2 * blend L a b) j (fun _ => (1:ℝ)) S i
  have htr : 0 ≤ tr := trail_nonneg hq0 j (fun _ => zero_le_one) S i
  have hc₀ : 0 ≤ 2 + 2 * |c| + tr := by positivity
  exact nonpos_of_pure (fun _ _ => True) (fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) hu hu2 _ _ hc₀
    (fun p B hp => abs_surplus_le hq0 c hp)
    (fun p B hp => (abs_residue_le c hp).trans (mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg c]) ((norm_nonneg _).trans (hp (fun _ _ => 1) ∅))))
    hL (fun _ _ _ => trivial) (fun K hK => by
      obtain ⟨C, hC, h⟩ := surplus_pure_le (u := u) hi hj hij hu c hq0 hK
      exact ⟨C, hC, fun k hk β D _ => h k hk β D⟩) β trivial hr

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
