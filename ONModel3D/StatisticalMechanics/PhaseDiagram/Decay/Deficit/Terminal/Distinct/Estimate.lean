module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct.Expansion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct.Mark

/-! The common difference of the shifted table, with a polynomial factor for each order, slow/translate.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct

open Finset MeasureTheory Report Deficit.Subspace

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {β s w A : ℝ} {R r k n d : ℕ} {p : ℤ} {E F : (SpinConfiguration N → ℝ) → ℝ}

theorem Prices.available (hc : Prices i j ν A R r p n F)
    (hr : Region s w A R r p) (hk : k ≤ 2*r) :
    Available (inside A R r p) r (2*r/depth A R r) (((r:ℝ)^n)^k)
      (fun x : Fin k → Site => F (appellAt i j ν R x)) := by
  intro b l hl
  refine (advance_rect (l := l) (Y := fun _ => outside A R r p)
    (fun _ _ hx => outside_slot hr (by omega) hx) _).trans ?_
  exact hc k hk b (by omega)

theorem Prices.linear (hc : Prices i j ν A R r p n E)
    (h : Setting β ν i j) (hr : Region s w A R r p) :
    Available (inside A R r p) r (2*r/depth A R r) ((r:ℝ)^n)
      (fun x : Fin 1 → Site => -E (signalAt i j ν R (x 0))) := by
  have h₁ := hc.available hr (k := 1) (by have := hr.order; omega)
  simp only [linear_read h,pow_one] at h₁
  intro b l hl
  rw [diff_neg]
  simpa only [rect,neg_sq] using h₁ b l hl

theorem piece_bound (h : Setting β ν i j) (hr : Region s w A R r p) (hk : k ≤ 2*r)
    (he : Prices i j ν A R r p n E) (hf : Prices i j ν A R r p n F)
    (S : Finset (Fin k)) :
    rect (fun _ => inside A R r p) (diff r (piece i j ν R E F S)) ≤
      (((k:ℝ)+1)*(2*r/depth A R r))^r * ((r:ℝ)^n)^k := by
  have hs : #S ≤ 2*r := (card_le_univ S).trans (by rwa [Fintype.card_fin])
  unfold piece
  simpa only [Fintype.card_fin] using groups_bound S (by positivity) (by positivity)
    (hf.available hr hs) (he.linear h hr)

theorem sum_bound (hr : 6 ≤ r) (hk : k ≤ 2*r) :
    (2:ℝ)^k * ((((k:ℝ)+1)*(2*r/d))^r * ((r:ℝ)^n)^k) ≤
      ((r:ℝ)^(2*n+5)/d)^r := by
  have hr' : (6:ℝ) ≤ r := by exact_mod_cast hr
  have hk' : (k:ℝ) ≤ 2*r := by exact_mod_cast hk
  have h₁ : (2:ℝ)^k ≤ ((r:ℝ)^2)^r := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  have h₂ : ((k:ℝ)+1)*(2*r/d) ≤ (r:ℝ)^3/d := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc
      _ ≤ (3*(r:ℝ)) * (2*r) := by gcongr; linarith
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hr' (sq_nonneg (r:ℝ))]
  have h₃ : ((r:ℝ)^n)^k ≤ ((r:ℝ)^(2*n))^r := by
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by linarith) ((Nat.mul_le_mul_left n hk).trans_eq (by ring))
  refine (mul_le_mul h₁ (mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ _) h₃
    (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  rw [← mul_pow,← mul_pow]
  congr 1
  rw [pow_add]
  ring

theorem highest (h : Setting β ν i j) (hr : Region s w A R r p)
    (he : Prices i j ν A R r p n E)
    {K l : ℕ} {D : Finset Site} {P : Protocol ↥D K} {ξ : Record K}
    {G : Record K → SpinConfiguration N → ℝ}
    (hq : Regular (signal i j D) ν.toMeasure) (hg : Weight G)
    (hf : Prices i j ν A R r p n (passing P (signal i j D) ν.toMeasure l ξ G)) :
    Highest i j ν A R r p (2*n+5) E (passing P (signal i j D) ν.toMeasure l ξ G) := by
  intro k _ hk
  rw [passing_shifted hq hg E,diff_sum]
  refine (rect_triangle univ _ _).trans ((sum_le_sum (fun S _ =>
    piece_bound h hr hk he hf S)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_finset,Fintype.card_fin]
  push_cast
  exact sum_bound ((by norm_num : 6 ≤ 216).trans hr.large) hk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct
end
