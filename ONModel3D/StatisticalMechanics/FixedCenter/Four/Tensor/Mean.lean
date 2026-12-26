module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor.Descent
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor.Refinement

/-! Remove the cubic error by subdividing the block columns and passing
to the limit as in Stiffness.Predict.Mean. At zero cross weight the
existing comparison of the two pure polynomials applies unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor

open Filter Finset Function Large.Wick
open Stiffness.Predict (reading state Fits rms lift avg_const coordinate abs_reading_le
  residue surplus abs_surplus_le abs_residue_le surplus_pure_le)
open scoped Topology

variable {τ κ : Type*} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {S : Finset τ} {i j : τ} {u : τ → κ → ℝ}

theorem nonpos_of_pure
    (hu : ∀ a k, |u a k| ≤ 1) (hu2 : ∀ a, ∑ k, u a k ^ 2 ≤ 1)
    (Λ ρ : ((τ → κ → ℤˣ) → Finset (τ ⊕ τ) → ℂ) →ₗ[ℝ] ℝ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hΛ : ∀ p B, (∀ σ T, ‖p σ T‖ ≤ B) → |Λ p| ≤ c₀ * B)
    (hρ : ∀ p B, (∀ σ T, ‖p σ T‖ ≤ B) → |ρ p| ≤ c₀ * B)
    (L : List (Column τ κ))
    (hp : ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 0 < k → ∀ (β : τ → κ → ℂ)
      (D : τ → τ → κ → κ → ℂ),
        Fits (reading S u) (fun a b => 2 * price L a b) K D (fun _ _ => 0) →
          Λ (state (reading S u) β D fun _ _ _ => 0) ≤
            1 / k ^ 3 * ρ (state (reading S u) β D fun _ _ _ => 0) ^ 2 +
              k * C * Large.Wick.gauge (coordinate β))
    (β : τ → κ → ℂ)
    (hr : ρ (state (reading S u) β (fun _ _ _ _ => 0) (cross (reading S u) L)) = 0) :
    Λ (state (reading S u) β (fun _ _ _ _ => 0) (cross (reading S u) L)) ≤ 0 := by
  let q : τ → τ → ℝ := fun a b => 2 * price L a b
  have hq0 (a b) : 0 ≤ q a b := mul_nonneg zero_le_two (price_nonneg L a b)
  let K := ∑ a, ∑ b, q a b
  have hK : 0 ≤ K := sum_nonneg fun a _ => sum_nonneg fun b _ => hq0 a b
  have hqK (a b) : q a b ≤ K := (single_le_sum (f := fun b => q a b) (fun b _ => hq0 a b)
    (mem_univ b)).trans (single_le_sum (f := fun a => ∑ b, q a b)
      (fun a _ => sum_nonneg fun b _ => hq0 a b) (mem_univ a))
  have hfits : Fits (reading S u) q K (fun _ _ _ _ => (0:ℂ)) (price L) := by
    refine ⟨fun _ _ _ _ => rfl, fun a b _ => ?_, fun a b _ _ => ?_⟩
    · simp [rms, lift, avg_const, q]
    · simpa using hqK a b
  set M : ℝ := ((Fintype.card κ : ℕ) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  set N : ℝ := ((Fintype.card ((τ × κ) ⊕ (τ × κ)) : ℕ) : ℝ) with hN
  let W := Large.Wick.gauge (coordinate β)
  have hW : 0 ≤ W := gauge_nonneg _
  obtain ⟨C, hC, hpure⟩ := hp K hK
  obtain ⟨Y₀, hY₀, hLY₀⟩ := exists_bound_list (L.map Column.radius)
  let Y := Y₀ * (M + 1)
  have hY : 0 ≤ Y := by positivity
  let l : ℝ := L.length * M
  have hl : 0 ≤ l := by positivity
  let X := Real.exp (l * ((N * Y) ^ 2 / 2)) * W
  have hX : 0 ≤ X := by positivity
  let p := state (reading S u) β (fun _ _ _ _ => 0) (cross (reading S u) L)
  have key (k : ℝ) (hk : 0 < k) : Λ p ≤ X * (k * C) := by
    obtain ⟨d, hd, H⟩ := exists_descent (reading S u) Λ ρ
      (c := c₀) (K := K) (A := 1 / k ^ 3) hc₀ hK (by positivity) hΛ hρ
      (abs_reading_le hu) (fun {_ _} hab y {_} hf => reading_bound hu2 hab y hf)
    have hE : 0 ≤ k * C := by positivity
    have hbound : ∀ᶠ m : ℕ in atTop, Λ p ≤ X * (k * C + l * (d * Y ^ 3) / √m) := by
      have hlim : Tendsto (fun m : ℕ => Y / √m) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      filter_upwards [hlim.eventually (ge_mem_nhds one_pos), eventually_gt_atTop 0] with m hm1 hm0
      have hm' : (0:ℝ) < m := by exact_mod_cast hm0
      have hsm : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hm'
      have hss : √(m:ℝ) * √m = m := Real.mul_self_sqrt hm'.le
      have h1 := H q (k * C) hE (hpure k hk) (Y / √m) (by positivity) hm1 (subdivide m L)
        (fun z hz s => by
          obtain ⟨y, hy, he⟩ := mem_subdivide hz
          rw [he, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hLY₀ y.radius (List.mem_map_of_mem hy) s) (by positivity)) hsm.le)
        β (fun _ _ _ _ => 0) (by rwa [price_subdivide hm0])
      rw [cross_subdivide hm0, hr, length_subdivide] at h1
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
    (hu2 : ∀ a, ∑ k, u a k ^ 2 ≤ 1) (c : ℝ) (L : List (Column τ κ))
    (β : τ → κ → ℂ)
    (hr : residue S i c (state (reading S u) β (fun _ _ _ _ => 0) (cross (reading S u) L)) = 0) :
    surplus (fun a b => 2 * price L a b) S i j c
      (state (reading S u) β (fun _ _ _ _ => 0) (cross (reading S u) L)) ≤ 0 := by
  have hq0 (a b) : 0 ≤ 2 * price L a b := mul_nonneg zero_le_two (price_nonneg L a b)
  let tr := trail (fun a b => 2 * price L a b) j (fun _ => (1:ℝ)) S i
  have htr : 0 ≤ tr := Stiffness.Predict.trail_nonneg hq0 j (fun _ => zero_le_one) S i
  have hc₀ : 0 ≤ 2 + 2 * |c| + tr := by positivity
  exact nonpos_of_pure hu hu2 _ _ hc₀
    (fun p B hp => abs_surplus_le hq0 c hp)
    (fun p B hp => (abs_residue_le c hp).trans (mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg c]) ((norm_nonneg _).trans (hp (fun _ _ => 1) ∅))))
    L (fun _ => surplus_pure_le (u := u) hi hj hij hu c hq0) β hr

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor
end
