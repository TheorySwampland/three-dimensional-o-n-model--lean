module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Piece

/-! The variance of a weighted sum of the bonds of a matching in a homogeneous
field, uniform-phase-diagram/arm/thermal.md, equation (1), and lines 28–57. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E] {N : ℕ+}
  {u v : E → I} {J : E → ℝ} {h κ : ℝ} {S : Finset E}

omit [Fintype I] [Fintype E] [DecidableEq E] in
theorem piece_admissible (hS : Matching u v S) {Δ : ℕ} {b₀ b₁ K : ℝ}
    (hd : ∀ i, ∀ s : Finset E, (∀ e ∈ s, u e = i ∨ v e = i) → s.card ≤ Δ) (hb : 0 ≤ b₀)
    (h0 : ∀ e, b₀ ≤ J e) (h1 : ∀ e, J e ≤ b₁) (hK : 1 ≤ K) (hbK : b₁ ≤ K)
    (hh1 : h ≤ 1) (hκ : 0 ≤ κ) (hκh : κ * K ≤ h) :
    (pieceFrame u v J h κ S).Admissible Δ (√b₀) K := by
  have hsK (e : E) : √(J e) ≤ K := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith only [hK], ?_⟩
    have := (h1 e).trans hbK
    nlinarith only [this, hK]
  have hsum (i : I) : ∑ p : {e // e ∈ S}, √(J p) * ends u v p i ≤ K := by
    have h2 : ∑ p : {e // e ∈ S}, √(J p) * ends u v p i ≤ ∑ p : {e // e ∈ S}, K * ends u v p i :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hsK p) (ends_nonneg _ _)
    refine h2.trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (by linarith only [hK]) (hS.sum_ends_le i)
  have hsum0 (i : I) : 0 ≤ ∑ p : {e // e ∈ S}, √(J p) * ends u v p i :=
    Finset.sum_nonneg fun p _ => mul_nonneg (Real.sqrt_nonneg _) (ends_nonneg _ _)
  exact
    { coupling := fun e => hb.trans (h0 e)
      field := fun i => sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (hsum i) hκ).trans hκh)
      strength := fun p => Real.sqrt_nonneg _
      pull := hκ
      loopless := fun p => hS.1 p p.property
      left_left := fun p q h => Subtype.ext (hS.2 p p.property q q.property (Or.inl h))
      left_right := fun p q h => Subtype.ext (hS.2 p p.property q q.property (Or.inr (Or.inl h)))
      right_right := fun p q h => Subtype.ext (hS.2 p p.property q q.property (Or.inr (Or.inr h)))
      lower := fun p => Real.sqrt_le_sqrt (h0 p)
      upper := fun p => hsK p
      degree := fun i s hs => by
        have h2 := hd i (s.map ⟨Subtype.val, Subtype.val_injective⟩) fun e he => by
          obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
          exact hs f hf
        rwa [Finset.card_map] at h2
      coupling_le := fun e => (h1 e).trans hbK
      field_le := fun i => (sub_le_self _ (mul_nonneg hκ (hsum0 i))).trans hh1
      pull_le := (le_mul_of_one_le_right hκ hK).trans (hκh.trans hh1)
      one_le := hK }

omit [DecidableEq I] [DecidableEq E] [Fintype I] [Fintype E] in
theorem continuous_bond (e : E) :
    Continuous fun s : I → Spin N => ⟪(s (u e)).val, (s (v e)).val⟫_ℝ :=
  (continuous_subtypeVal.comp (continuous_apply _)).inner (𝕜 := ℝ)
    (continuous_subtypeVal.comp (continuous_apply _))

/-- The variance of the bonds of a matching. -/
theorem exists_matching_variance (hN : 2 ≤ (N : ℕ)) (hS : Lift.SpinBound N) (Δ : ℕ) {b₀ b₁ : ℝ}
    (hb : 0 < b₀) : ∃ C : ℝ, 0 < C ∧ ∀ (I E : Type) [Fintype I] [Fintype E] [DecidableEq I]
      [DecidableEq E] (u v : E → I) (J : E → ℝ) (h : ℝ),
      (∀ i, ∀ s : Finset E, (∀ e ∈ s, u e = i ∨ v e = i) → s.card ≤ Δ) → (∀ e, b₀ ≤ J e) →
      (∀ e, J e ≤ b₁) → 0 < h → h ≤ 1 → ∀ (a : Fin N) (S : Finset E), Matching u v S →
      ∀ b : E → ℝ, covariance (Plane.energy a u v J (fun _ => h) 0)
        (fun s : I → Spin N => ∑ p : {e // e ∈ S}, b p * ⟪(s (u p)).val, (s (v p)).val⟫_ℝ)
        (fun s => ∑ p : {e // e ∈ S}, b p * ⟪(s (u p)).val, (s (v p)).val⟫_ℝ) ≤
          C * h ^ (-(2 / 3) : ℝ) * ∑ p : {e // e ∈ S}, b p ^ 2 := by
  let K := max 1 b₁
  have hK : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := one_pos.trans_le hK
  obtain ⟨c, hc0, hc⟩ := hS (Δ + 2) (√b₀) (2 * K) (Real.sqrt_pos.mpr hb)
  obtain ⟨C, hC, hv⟩ := Frame.exists_square_variance hN (d := Δ) (K := K) (Real.sqrt_nonneg b₀)
    (fun I E _ _ => hc I E) hc0
  have hKr : 0 < K ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hK0 _
  refine ⟨2 * (C * K ^ (2 / 3 : ℝ) / b₀ ^ 2) + 4 / b₀, by positivity, ?_⟩
  intro I E _ _ _ _ u v J h hd h0 h1 hh hh1 a S hM b
  have hJ (e : E) : 0 < J e := hb.trans_le (h0 e)
  have hJ0 (e : E) : 0 ≤ J e := (hJ e).le
  let κ := h / K
  have hκ : 0 < κ := div_pos hh hK0
  let M := pieceFrame u v J h κ S
  have hA : M.Admissible Δ (√b₀) K := piece_admissible hM hd hb.le h0 h1 hK (le_max_right _ _)
    hh1 hκ.le (div_mul_cancel₀ _ hK0.ne').le
  let H := Plane.energy a u v J (fun _ => h) (0 : (I → Spin N) → ℝ)
  have hH : Continuous H := Plane.continuous_energy continuous_const
  let w (p : {e // e ∈ S}) : ℝ := b p / J p
  let F := M.squares a w
  have hF : Continuous F := M.continuous_squares a w
  let x (i : I) : ℝ := ∑ p : {e // e ∈ S}, κ * (w p * √(J p)) * ends u v p i
  let G (s : I → Spin N) : ℝ := ∑ i, x i * (s i).val a
  have hG : Continuous G := continuous_finsetSum _ fun i _ => continuous_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply i)))
  let c' : ℝ := ∑ p : {e // e ∈ S}, w p * (J p + κ ^ 2 / 2)
  have he (s : I → Spin N) : ∑ p : {e // e ∈ S}, b p * ⟪(s (u p)).val, (s (v p)).val⟫_ℝ =
      F s - G s + -c' := by
    have hG' : G s = ∑ p : {e // e ∈ S}, κ * (w p * √(J p)) *
        ((s (u p)).val a + (s (v p)).val a) := by
      simp only [G, x, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← sum_ends (u := u) (v := v) (p : E) fun i => (s i).val a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hG', ← sub_eq_add_neg]
    simp only [F, Frame.squares, c']
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show ‖M.pole a p s‖ ^ 2 / 2 = _ from pole_sq hJ0 a p s]
    have h2 : w p * J p = b p := div_mul_cancel₀ _ (hJ p).ne'
    linear_combination (-⟪(s (u p)).val, (s (v p)).val⟫_ℝ) * h2
  simp only [he]
  have hs := variance_add_const (F := fun s => F s - G s) hH (hF.sub hG) (-c')
  refine hs.le.trans ?_
  refine (variance_sub_le hH hF hG).trans ?_
  let B := ∑ p : {e // e ∈ S}, b p ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun p _ => sq_nonneg _
  let q := h ^ (-(2 / 3) : ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos hh _
  have hq1 : 1 ≤ q := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1 (by norm_num)
  have e1 : covariance H F F ≤ C * K ^ (2 / 3 : ℝ) / b₀ ^ 2 * q * B := by
    have h2 := hv I {e // ¬e ∈ S} {e // e ∈ S} M hA hκ a w
    have h3 : M.grown a = fun s => H s + ∑ p : {e // e ∈ S}, (J p + κ ^ 2 / 2) :=
      funext fun s => grown_eq hJ0 a s
    rw [h3, covariance_add_const] at h2
    refine h2.trans ?_
    have h4 : κ ^ (-(2 / 3) : ℝ) = K ^ (2 / 3 : ℝ) * q := by
      rw [Real.div_rpow hh.le hK0.le, Real.rpow_neg hK0.le, div_inv_eq_mul, mul_comm]
    have h5 : ∑ p, w p ^ 2 ≤ B / b₀ ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hb 2)
        (pow_le_pow_left₀ hb.le (h0 p) 2)
    change C * κ ^ (-(2 / 3) : ℝ) * _ ≤ _
    rw [h4]
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
    ring
  have e2 : covariance H G G ≤ 2 / b₀ * q * B := by
    obtain ⟨b', hab⟩ : ∃ b' : Fin N, a ≠ b' := by
      have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
      obtain ⟨b', hb'⟩ := exists_ne a
      exact ⟨b', hb'.symm⟩
    refine (linear_variance_le (u := u) (v := v) hab hJ0 hh x).trans ?_
    have h2 (i : I) : x i ^ 2 ≤ ∑ p : {e // e ∈ S}, κ ^ 2 * (b p ^ 2 / b₀) * ends u v p i := by
      have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p : {e // e ∈ S} => κ * (w p * √(J p)) * √(ends u v p i)) fun p => √(ends u v p i)
      have h4 (p : {e // e ∈ S}) : √(ends u v p i) ^ 2 = ends u v p i :=
        Real.sq_sqrt (ends_nonneg _ _)
      have h5 : ∑ p : {e // e ∈ S}, κ * (w p * √(J p)) * √(ends u v p i) * √(ends u v p i) = x i :=
        Finset.sum_congr rfl fun p _ => by rw [mul_assoc, ← sq, h4]
      rw [h5] at h3
      simp only [mul_pow, h4] at h3
      refine h3.trans ((mul_le_of_le_one_right (Finset.sum_nonneg fun p _ => mul_nonneg
        (by positivity) (ends_nonneg _ _)) (hM.sum_ends_le i)).trans ?_)
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (ends_nonneg _ _)
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg κ)
      rw [Real.sq_sqrt (hJ0 p), div_pow]
      have h6 : b p ^ 2 / J p ^ 2 * J p = b p ^ 2 / J p := by
        have := (hJ p).ne'
        field_simp
      rw [h6]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hb (h0 p)
    have h3 : ∑ i, x i ^ 2 ≤ 2 * (κ ^ 2 * (B / b₀)) := by
      refine (Finset.sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_)
      rw [Finset.sum_comm]
      have h4 (p : {e // e ∈ S}) : ∑ i, κ ^ 2 * (b p ^ 2 / b₀) * ends u v p i =
          2 * (κ ^ 2 * (b p ^ 2 / b₀)) := by
        have h5 := sum_ends (u := u) (v := v) (p : E) fun _ => κ ^ 2 * (b p ^ 2 / b₀)
        rw [two_mul, ← h5]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      simp only [h4, ← Finset.mul_sum]
      rw [Finset.sum_div]
    have h4 : κ ≤ h := div_le_self hh.le hK
    have h5 : κ ^ 2 ≤ h * q := by
      calc κ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hκ.le h4 2
        _ = h * h := sq h
        _ ≤ h * q := mul_le_mul_of_nonneg_left (hh1.trans hq1) hh.le
    rw [div_le_iff₀ hh]
    refine h3.trans ?_
    have h6 := mul_le_mul_of_nonneg_right h5 (div_nonneg hB hb.le)
    calc 2 * (κ ^ 2 * (B / b₀)) ≤ 2 * (h * q * (B / b₀)) := by linarith only [h6]
      _ = _ := by ring
  calc 2 * covariance H F F + 2 * covariance H G G ≤
        2 * (C * K ^ (2 / 3 : ℝ) / b₀ ^ 2 * q * B) + 2 * (2 / b₀ * q * B) := by
        linarith only [e1, e2]
    _ = _ := by ring


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
