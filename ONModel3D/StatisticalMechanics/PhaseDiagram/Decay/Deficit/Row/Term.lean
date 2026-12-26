module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Scale

/-! The terms of the path bound as powers of `m`, slow/far.md, the end points, the last
steps and the comparison of the exponents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset

variable {ζ C₀ m κ μ W d c₀ : ℝ} {D L K : ℕ}


/-- The unit of the path bound. -/
def level (ζ C₀ m κ W d : ℝ) : ℝ := C₀ * W^8 * (d * m^(κ/2 - ζ/10))

namespace Scale

variable (h : Scale ζ C₀ m κ μ D L W)

include h

theorem pow_two_le : W^2 ≤ W^8 := pow_le_pow_right₀ h.one_le_width (by norm_num)

theorem unit_le {x a e : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (ha : a ≤ x * (C₀ * W^2 * (d * m^e)))
    (he : e ≤ κ/2 - ζ/10) : a ≤ x * level ζ C₀ m κ W d := by
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ hx)
  have h1 := h.one_le
  have h2 := h.pow_two_le
  have h3 := rpow_exp_le h.base he
  have h4 := Real.rpow_pos_of_pos h.m_pos e
  have h5 := h.one_le_width
  rw [level]
  gcongr

theorem overlap_le : (2*(L:ℝ)+1)^2 ≤ 4 * W^2 := by
  have := h.width_le
  have h1 : (0:ℝ) ≤ L := Nat.cast_nonneg _
  nlinarith

theorem one_le_overlap : 1 + (2*(L:ℝ)+1)^2 ≤ 5 * W^2 := by
  have := h.overlap_le
  have := h.one_le_width
  nlinarith

/-- The forms of the tangent vectors. -/
theorem form_le {C J : Type} [Fintype C] [Fintype J] [DecidableEq C] {M : Matrix C C ℝ}
    {X : Matrix C J ℝ} (hd : 0 < d) (hc : 0 < c₀) (hM : Schatten.norm 4 M ≤ d * m^(-2*μ) / c₀)
    (hX : Op X ((2*L+1)^2)) (hX' : total X ≤ m^(κ + 2*(ζ/1000))) :
    ∑ l, X.col l ⬝ᵥ M *ᵥ X.col l ≤
      5 * W^2 * (d * m^(-2*μ) / c₀ * m^(3/4*(κ + 2*(ζ/1000)))) := by
  have h0 := h.m_pos
  set l := d * m^(-2*μ) / c₀
  have hl : 0 < l := div_pos (mul_pos hd (Real.rpow_pos_of_pos h0 _)) hc
  set ρ := κ + 2*(ζ/1000)
  have hθ : 0 < l * m^(-(1/4)*ρ) := mul_pos hl (Real.rpow_pos_of_pos h0 _)
  refine (form_sum_le hθ hM (by positivity) (hX.transpose (by positivity)) hX').trans ?_
  have h1 : l * m^(-(1/4)*ρ) * m^ρ = l * m^(3/4*ρ) := by
    rw [mul_assoc, ← Real.rpow_add h0]; congr 2; ring
  have h2 : l^4 / (l * m^(-(1/4)*ρ))^3 = l * m^(3/4*ρ) := by
    rw [mul_pow, rpow_nat h0, div_eq_iff (by positivity)]
    have : m^(3/4*ρ) * m^(-(1/4)*ρ*(3:ℕ)) = 1 := by
      rw [← Real.rpow_add h0]
      have : 3/4*ρ + -(1/4)*ρ*(3:ℕ) = 0 := by push_cast; ring
      rw [this, Real.rpow_zero]
    linear_combination (-l^4) * this
  rw [h1, h2]
  have h3 := mul_le_mul_of_nonneg_right h.one_le_overlap
    (mul_nonneg hl.le (Real.rpow_nonneg h0.le (3/4*ρ)))
  linarith

theorem small_exp : ζ ≤ 1/1000 ∧ 0 < ζ ∧ 0 ≤ κ ∧ κ ≤ 1 :=
  ⟨h.small, h.pos, h.rank_nonneg, h.rank_le⟩

/-- The end points. -/
theorem ends_le (hd : 0 < d) (hc : 0 < c₀) {n Q : ℝ} (hQ0 : 0 ≤ Q)
    (hn : n ≤ if κ < 1/20 then 2 * C₀ * m^(1/10000 + 105/100:ℝ) else C₀ * m^(1/10000:ℝ))
    (hQ : Q ≤ 5 * W^2 * (d * m^(-2*μ) / c₀ * m^(3/4*(κ + 2*(ζ/1000))))) :
    2 * (n * (rowLevel c₀ m κ * Q)) ≤ 40 * level ζ C₀ m κ W d := by
  have h0 := h.m_pos
  obtain ⟨h1,h2,h3,h4⟩ := h.small_exp
  have hβ := h.rowLevel_pos (κ := κ) hc
  have hC := h.one_le
  have hW := h.one_le_width
  have hp (x : ℝ) : 0 < m^x := Real.rpow_pos_of_pos h0 x
  by_cases hκ : κ = 1
  · rw [ite_eq_right (by rw [hκ]; norm_num)] at hn
    have h5 : 2 * (n * (rowLevel c₀ m κ * Q)) ≤ 2 * ((C₀ * m^(1/10000:ℝ)) *
        ((c₀ * m^(-(26/100):ℝ)) * (5 * W^2 * (d * 1 / c₀ * m^(3/4*(κ + 2*(ζ/1000))))))) := by
      have h6 : rowLevel c₀ m κ = c₀ * m^(-(26/100):ℝ) := ite_eq_left hκ
      rw [h6] at hβ ⊢
      have h7 : m^(-2*μ) ≤ 1 := by
        rw [← Real.rpow_zero m]; exact rpow_exp_le h.base (by linarith [h.base_nonneg])
      have h8 : Q ≤ 5 * W^2 * (d * 1 / c₀ * m^(3/4*(κ + 2*(ζ/1000)))) := hQ.trans (by
        have := (hp (3/4*(κ + 2*(ζ/1000)))).le
        gcongr)
      gcongr
    refine h.unit_le (e := 1/10000 + (-(26/100) + 3/4*(κ + 2*(ζ/1000)))) (by norm_num) hd.le
      (h5.trans ?_) (by rw [hκ]; linarith)
    rw [Real.rpow_add h0, Real.rpow_add h0]
    have h6 : 0 ≤ C₀ * W^2 * (d * (m^(1/10000:ℝ) * (m^(-(26/100):ℝ) *
      m^(3/4*(κ + 2*(ζ/1000)))))) := by
      have := hp (1/10000); have := hp (-(26/100)); have := hp (3/4*(κ + 2*(ζ/1000)))
      positivity
    calc _ = 10 * (C₀ * W^2 * (d * (m^(1/10000:ℝ) * (m^(-(26/100):ℝ) *
          m^(3/4*(κ + 2*(ζ/1000))))))) := by field_simp; ring
      _ ≤ _ := by linarith
  · have hμ : μ = 1 := h.top.resolve_left hκ
    have h5 : n ≤ 2 * C₀ * m^(1/10000 + 105/100:ℝ) := by
      refine hn.trans ?_
      split_ifs
      · exact le_rfl
      · have := rpow_exp_le h.base (show (1/10000:ℝ) ≤ 1/10000 + 105/100 by norm_num)
        have := hp (1/10000 + 105/100)
        nlinarith
    have h6 : rowLevel c₀ m κ = 2 * c₀ := ite_eq_right hκ
    rw [h6]
    have h7 : 2 * (n * (2 * c₀ * Q)) ≤ 2 * ((2 * C₀ * m^(1/10000 + 105/100:ℝ)) * (2 * c₀ *
        (5 * W^2 * (d * m^(-2*μ) / c₀ * m^(3/4*(κ + 2*(ζ/1000))))))) := by gcongr
    refine h.unit_le (e := (1/10000 + 105/100) + (-2*μ + 3/4*(κ + 2*(ζ/1000)))) (by norm_num) hd.le
      (h7.trans (le_of_eq ?_)) (by rw [hμ]; linarith)
    rw [Real.rpow_add h0 (1/10000 + 105/100), Real.rpow_add h0 (-2*μ)]
    field_simp; ring

/-- The change of the kept rows. -/
theorem change_unit (hd : 0 < d) {n E : ℝ} (hn : κ = 1 → n ≤ m^(91/100:ℝ))
    (hn' : κ ≠ 1 → n = 0) (hE : E ≤ d^2) :
    (2*(L:ℝ)+1)^2 * (√n * √E) ≤ 4 * level ζ C₀ m κ W d := by
  have h0 := h.m_pos
  obtain ⟨h1,h2,h3,h4⟩ := h.small_exp
  have hC := h.one_le
  have hW := h.one_le_width
  have h5 : √E ≤ d := by rw [Real.sqrt_le_left hd.le]; exact hE
  by_cases hκ : κ = 1
  · have h6 : √n ≤ m^(91/200:ℝ) := by
      rw [Real.sqrt_le_left (Real.rpow_nonneg h0.le _), rpow_nat h0]
      refine (hn hκ).trans (le_of_eq ?_); norm_num
    refine h.unit_le (e := 91/200) (by norm_num) hd.le ?_ (by rw [hκ]; linarith)
    have h7 := Real.rpow_pos_of_pos h0 (91/200)
    calc _ ≤ 4 * W^2 * (m^(91/200:ℝ) * d) := by
          have := h.overlap_le
          gcongr
      _ = 4 * (1 * W^2 * (d * m^(91/200:ℝ))) := by ring
      _ ≤ _ := by gcongr
  · rw [hn' hκ, Real.sqrt_zero, zero_mul, mul_zero, level]
    have := Real.rpow_pos_of_pos h0 (κ/2 - ζ/10)
    positivity

/-- The last steps of the segments. -/
theorem steps_le (hd : 0 < d) {n S : ℝ} (hS0 : 0 ≤ S)
    (hn : n ≤ if κ < 1/20 then 2 * C₀ * m^(1/10000 + 105/100:ℝ) else C₀ * m^(1/10000:ℝ))
    (hS : S ≤ d * m^(-2*μ)) :
    9/4 * (n * ((2*(L:ℝ)+1)^2 * S)) ≤ 18 * level ζ C₀ m κ W d := by
  have h0 := h.m_pos
  obtain ⟨h1,h2,h3,h4⟩ := h.small_exp
  have hC := h.one_le
  have hW := h.one_le_width
  have h5 := h.overlap_le
  have hp (x : ℝ) : 0 < m^x := Real.rpow_pos_of_pos h0 x
  by_cases hκ : κ = 1
  · rw [ite_eq_right (by rw [hκ]; norm_num)] at hn
    have h6 : S ≤ d * 1 := hS.trans (by
      have h7 : m^(-2*μ) ≤ 1 := by
        rw [← Real.rpow_zero m]; exact rpow_exp_le h.base (by linarith [h.base_nonneg])
      gcongr)
    have h7 : 9/4 * (n * ((2*(L:ℝ)+1)^2 * S)) ≤
        9/4 * ((C₀ * m^(1/10000:ℝ)) * (4 * W^2 * (d * 1))) := by
      have := hp (1/10000)
      gcongr
    refine h.unit_le (e := 1/10000) (by norm_num) hd.le (h7.trans ?_) (by rw [hκ]; linarith)
    have : 0 ≤ C₀ * W^2 * (d * m^(1/10000:ℝ)) := by have := hp (1/10000); positivity
    linarith
  · have hμ : μ = 1 := h.top.resolve_left hκ
    have h6 : n ≤ 2 * C₀ * m^(1/10000 + 105/100:ℝ) := by
      refine hn.trans ?_
      split_ifs
      · exact le_rfl
      · have := rpow_exp_le h.base (show (1/10000:ℝ) ≤ 1/10000 + 105/100 by norm_num)
        have := hp (1/10000 + 105/100)
        nlinarith
    have h7 : 9/4 * (n * ((2*(L:ℝ)+1)^2 * S)) ≤
        9/4 * ((2 * C₀ * m^(1/10000 + 105/100:ℝ)) * (4 * W^2 * (d * m^(-2*μ)))) := by
      have := hp (1/10000 + 105/100)
      gcongr
    refine h.unit_le (e := (1/10000 + 105/100) + -2*μ) (by norm_num) hd.le
      (h7.trans (le_of_eq ?_)) (by rw [hμ]; linarith)
    rw [Real.rpow_add h0 (1/10000 + 105/100)]; ring

/-- The terminal steps paid for on the tested columns, onset/jump.md (2). The second
overlap factor fits in the existing eighth power of the width. -/
theorem jump_steps_le (hd : 0 < d) {n S : ℝ} (hS0 : 0 ≤ S)
    (hn : n ≤ if κ < 1/20 then 2 * C₀ * m^(1/10000 + 105/100:ℝ) else C₀ * m^(1/10000:ℝ))
    (hS : S ≤ d * m^(-2*μ)) :
    9/4 * (n * (((2*(L:ℝ)+1)^2)^2 * (m^(κ + 2*(ζ/1000)))^(99/200:ℝ) * S)) ≤
      72 * level ζ C₀ m κ W d := by
  have h0 := h.m_pos
  have hC := h.one_le
  have hW := h.one_le_width
  let a : ℝ := if κ < 1/20 then 1/10000 + 105/100 else 1/10000
  let z : ℝ := (κ + 2*(ζ/1000)) * (99/200)
  have hn' : n ≤ 2 * C₀ * m^a := by
    refine hn.trans ?_
    unfold a
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h0.le _)
  have hL : ((2*(L:ℝ)+1)^2)^2 ≤ 16 * W^8 := by
    calc _ ≤ (4 * W^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h.overlap_le 2
      _ = 16 * W^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW (by norm_num)) (by norm_num)
  have hpow : m^a * (m^z * m^(-2*μ)) ≤ m^(κ/2 - ζ/10) := by
    rw [← Real.rpow_add h0, ← Real.rpow_add h0]
    refine rpow_exp_le h.base ?_
    unfold a z
    split_ifs with hκ
    · have hμ : μ = 1 := h.top.resolve_left (by linarith)
      linarith [h.small, h.rank_nonneg]
    · linarith [h.small, h.base_nonneg]
  rw [← Real.rpow_mul h0.le, level]
  calc _ ≤ 9/4 * ((2 * C₀ * m^a) * (16 * W^8 * m^z * (d * m^(-2*μ)))) := by gcongr
    _ = 72 * (C₀ * W^8 * (d * (m^a * (m^z * m^(-2*μ))))) := by ring
    _ ≤ _ := by gcongr

/-- The local variation. -/
theorem splits_unit (hd : 0 < d) {c : ℝ} (hc : c ≤ m^(-2*ζ) * d) :
    4 * (16*W^4)^2 * √(m^(κ + 2*(ζ/1000))) * c ≤ 1024 * level ζ C₀ m κ W d := by
  have h0 := h.m_pos
  obtain ⟨h1,h2,h3,h4⟩ := h.small_exp
  have hC := h.one_le
  have hW := h.one_le_width
  have h5 : √(m^(κ + 2*(ζ/1000))) = m^((κ + 2*(ζ/1000))/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h0.le]; ring_nf
  have h6 := Real.rpow_pos_of_pos h0 ((κ + 2*(ζ/1000))/2)
  have h7 : m^((κ + 2*(ζ/1000))/2) * m^(-2*ζ) ≤ m^(κ/2 - ζ/10) := by
    rw [← Real.rpow_add h0]; exact rpow_exp_le h.base (by linarith)
  rw [h5, level]
  calc _ ≤ 4 * (16*W^4)^2 * m^((κ + 2*(ζ/1000))/2) * (m^(-2*ζ) * d) := by gcongr
    _ = 1024 * (1 * W^8 * (d * (m^((κ + 2*(ζ/1000))/2) * m^(-2*ζ)))) := by ring
    _ ≤ _ := by gcongr

/-- The deduction for a large rank. -/
theorem factors_unit (hd : 0 < d) (hκ : 1/20 ≤ κ) {n : ℝ} (hn : n ≤ C₀ * m^(1/10000:ℝ)) :
    n * (16 * (16*W^4)^2 * (m^(κ + 2*(ζ/1000)))^(99/200:ℝ) * √d^2) ≤
      4096 * level ζ C₀ m κ W d := by
  have h0 := h.m_pos
  obtain ⟨h1,h2,h3,h4⟩ := h.small_exp
  have hC := h.one_le
  have hW := h.one_le_width
  rw [Real.sq_sqrt hd.le, ← Real.rpow_mul h0.le, level]
  have h6 := Real.rpow_pos_of_pos h0 ((κ + 2*(ζ/1000))*(99/200))
  have h7 : m^(1/10000:ℝ) * m^((κ + 2*(ζ/1000))*(99/200)) ≤ m^(κ/2 - ζ/10) := by
    rw [← Real.rpow_add h0]; exact rpow_exp_le h.base (by linarith)
  calc _ ≤ (C₀ * m^(1/10000:ℝ)) * (16 * (16*W^4)^2 * m^((κ + 2*(ζ/1000))*(99/200)) * d) := by gcongr
    _ = 4096 * (C₀ * W^8 * (d * (m^(1/10000:ℝ) * m^((κ + 2*(ζ/1000))*(99/200))))) := by ring
    _ ≤ _ := by gcongr

/-- The deduction for a small rank. -/
theorem small_unit (hd : 0 < d) (hκ : κ < 1/20) {n t : ℝ} (hn : n ≤ C₀ * m^(1/10000:ℝ))
    (ht0 : 0 ≤ t) (ht : t ≤ m^(κ + 2*(ζ/1000))) :
    (n * ((√d/(√d * m^(-(3/100):ℝ)))^7 * segmentCost d m ^ 2) + (√d * m^(-(3/100):ℝ))^2) * t ≤
      2 * level ζ C₀ m κ W d := by
  have h0 := h.m_pos
  obtain ⟨h1,h2,h3,h4⟩ := h.small_exp
  have hC := h.one_le
  have hW := h.one_le_width
  have hs : 0 < √d := Real.sqrt_pos.mpr hd
  have hp (x : ℝ) : 0 < m^x := Real.rpow_pos_of_pos h0 x
  have e1 : (√d/(√d * m^(-(3/100):ℝ)))^7 = m^(21/100:ℝ) := by
    rw [div_mul_eq_div_div, div_self hs.ne', Real.rpow_neg h0.le, one_div, inv_inv, rpow_nat h0]
    norm_num
  have e2 : segmentCost d m ^ 2 = d * m^(-(30/100):ℝ) := by
    rw [segmentCost, mul_pow, Real.sq_sqrt hd.le, rpow_nat h0]; norm_num
  have e3 : (√d * m^(-(3/100):ℝ))^2 = d * m^(-(6/100):ℝ) := by
    rw [mul_pow, Real.sq_sqrt hd.le, rpow_nat h0]; norm_num
  rw [e1, e2, e3]
  have h5 : m^(1/10000:ℝ) * (m^(21/100:ℝ) * m^(-(30/100):ℝ)) ≤ m^(-(6/100):ℝ) := by
    rw [← Real.rpow_add h0, ← Real.rpow_add h0]
    exact rpow_exp_le h.base (by norm_num)
  have h6 : m^(-(6/100):ℝ) * m^(κ + 2*(ζ/1000)) ≤ m^(κ/2 - ζ/10) := by
    rw [← Real.rpow_add h0]; exact rpow_exp_le h.base (by linarith)
  have h7 : n * (m^(21/100:ℝ) * (d * m^(-(30/100):ℝ))) + d * m^(-(6/100):ℝ) ≤
      2 * C₀ * d * m^(-(6/100):ℝ) := by
    have h8 : n * (m^(21/100:ℝ) * (d * m^(-(30/100):ℝ))) ≤ C₀ * d * m^(-(6/100):ℝ) := by
      calc _ ≤ (C₀ * m^(1/10000:ℝ)) * (m^(21/100:ℝ) * (d * m^(-(30/100):ℝ))) := by
            have := hp (21/100); have := hp (-(30/100))
            gcongr
        _ = C₀ * d * (m^(1/10000:ℝ) * (m^(21/100:ℝ) * m^(-(30/100):ℝ))) := by ring
        _ ≤ _ := by gcongr
    have h9 : 1 * (d * m^(-(6/100):ℝ)) ≤ C₀ * (d * m^(-(6/100):ℝ)) := by
      have := hp (-(6/100))
      gcongr
    linarith
  have h8 : (1:ℝ) ≤ W^8 := one_le_pow₀ hW
  have h9 := hp (-(6/100)); have h10 := hp (κ + 2*(ζ/1000)); have h11 := hp (κ/2 - ζ/10)
  rw [level]
  calc _ ≤ 2 * C₀ * d * m^(-(6/100):ℝ) * m^(κ + 2*(ζ/1000)) := by gcongr
    _ = 2 * (C₀ * 1 * (d * (m^(-(6/100):ℝ) * m^(κ + 2*(ζ/1000))))) := by ring
    _ ≤ _ := by gcongr

end Scale

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
