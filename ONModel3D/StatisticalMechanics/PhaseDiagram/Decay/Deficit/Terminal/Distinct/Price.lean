module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct.Action

/-! The rough square sum of common differences and a simultaneous exceptional set via the posterior maximal inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct

open Finset MeasureTheory Report Deficit.Subspace

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {β A B M : ℝ} {p : ℤ} {R r b k n : ℕ}

/-- The position expense for a single order of the table and of the difference. -/
def price (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (A : ℝ)
    (R r : ℕ) (p : ℤ) (k b : ℕ) : SpinConfiguration N → ℝ :=
  expense ν p 1 (Fintype.piFinset fun _ : Fin k => outside A R r p) (reading i j ν R b)

theorem integral_price (h : Setting β ν i j) (hr : 1 ≤ r)
    (hf : Full i j ν A R r 2 B) (hk : 1 ≤ k) (hk' : k ≤ 2*r) (hb : b ≤ r) :
    (∫ σ, price i j ν A R r p k b σ ∂ν.toMeasure) ≤
      ((r:ℝ)^(B*k) * (2*r/depth A R r)^b)^2 := by
  let d := depth A R r
  let f := forecast (k := k) i j ν R 2 p
  let z := (2*(r:ℝ)/d)^b
  let X := Fintype.piFinset fun _ : Fin k => outside A R r p
  let Y := fun _ : Fin k => front₀ p d R R
  let m := d / r * b
  have hi (x : Fin k → Site) (_ : x ∈ X) :=
    (Screen.tame_pow (drawn_tame (ν := ν) (p := p)
      (tame_reading (i := i) (j := j) (R := R) (Current.signed h.state).1 b x)) 2).integrable
        (μ := ν.toMeasure)
  have hx : (∑ x ∈ X, f (back m x)^2) ≤ rect Y f ^ 2 := by
    rw [rect_sq]
    refine sum_le_sum_of_injOn (back m) (back_injective m).injOn ?_ (fun _ _ => le_rfl)
      (fun _ _ _ => sq_nonneg _)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact Fintype.mem_piFinset.mpr fun a => back_slot (back_room hb) (Fintype.mem_piFinset.mp hx a)
  simp only [price,expense,pow_one]
  rw [integral_finsetSum _ hi]
  refine (sum_le_sum (s := X) (fun x hx =>
    drawn_read (i := i) (j := j) (R := R) h.state hr hb x (Fintype.mem_piFinset.mp hx))).trans ?_
  simp only [mul_pow,← mul_sum]
  rw [mul_comm (((r:ℝ)^(B*k))^2) _]
  exact mul_le_mul_of_nonneg_left (hx.trans (pow_le_pow_left₀
    (rect_nonneg _ _) (hf p k hk hk') 2)) (sq_nonneg z)

/-- Uniform threshold for all posterior means of the same orders. -/
def limit (n r d k b : ℕ) : ℝ := ((r:ℝ)^n)^k * (2*r/d)^b

theorem price_limit (hr : 1 ≤ r) (hk : 1 ≤ k) (hm : 0 ≤ M)
    (hn : B + M + 4 ≤ n) (d b : ℕ) :
    ((r:ℝ)^(B*k) * (2*r/d)^b)^2 ≤ limit n r d k b ^ 2 * (r:ℝ)^(-(M+4)) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he : ((r:ℝ)^(B*k)) ^ (2:ℕ) ≤ (((r:ℝ)^n)^k)^2 * (r:ℝ)^(-(M+4)) := by
    rw [← Real.rpow_mul_natCast hr₀.le,← Real.rpow_natCast (x := (r:ℝ)) n,
      ← Real.rpow_mul_natCast hr₀.le,← Real.rpow_mul_natCast hr₀.le,
      ← Real.rpow_add hr₀]
    refine Real.rpow_le_rpow_of_exponent_le hr' ?_
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hk' (show 0 ≤ M+4 by linarith)]
  rw [limit,mul_pow,mul_pow,mul_right_comm _ _ ((r:ℝ)^(-(M+4)))]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

theorem all_price (h : Setting β ν i j) (hr : 2 ≤ r) (hf : Full i j ν A R r 2 B)
    (hm : 0 ≤ M) (hn : B + M + 4 ≤ n)
    {K : ℕ} {D : Finset Site} (P : Protocol ↥D K) (hq : Regular (signal i j D) ν.toMeasure)
    (p : ℤ) :
    Outside P (signal i j D) ν.toMeasure ((r:ℝ)^(-M)) fun ξ =>
      ∀ k, 1 ≤ k → k ≤ 2*r → ∀ b ≤ r, ∀ l ≤ K,
        after P (signal i j D) ν.toMeasure l ξ (price i j ν A R r p k b) ≤
          limit n r (depth A R r) k b ^ 2 := by
  let s := Icc 1 (2*r) ×ˢ range (r+1)
  let F (z : ℕ × ℕ) (ξ : Record K) := ∀ l ≤ K,
    after P (signal i j D) ν.toMeasure l ξ (price i j ν A R r p z.1 z.2) ≤
      limit n r (depth A R r) z.1 z.2 ^ 2
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0:ℝ) < r := by linarith
  have hu (z) (hz : z ∈ s) :
      Outside P (signal i j D) ν.toMeasure ((r:ℝ)^(-(M+4))) (F z) := by
    obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
    obtain ⟨hk,hk'⟩ := mem_Icc.mp hz₁
    have hb := Nat.le_of_lt_succ (mem_range.mp hz₂)
    have hd : (0:ℝ) < depth A R r := Nat.cast_pos.mpr (depth_one _ _ _)
    refine Outside.maximal P hq (G := price i j ν A R r p z.1 z.2)
      (v := limit n r (depth A R r) z.1 z.2 ^ 2) (fun _ => expense_nonneg _)
      (expense_tame (fun x => tame_reading (Current.signed h.state).1 _ x)).integrable
      (by unfold limit; positivity) ?_
    exact (integral_price h (by omega) hf hk hk' hb).trans (price_limit (by omega) hk hm hn _ _)
  refine (Outside.uniform hq hu).mono ?_ fun ξ hξ k hk hk' b hb =>
    hξ (k,b) (mem_product.mpr ⟨mem_Icc.mpr ⟨hk,hk'⟩,mem_range.mpr (by dsimp; omega)⟩)
  have hs : (#s:ℝ) ≤ (r:ℝ)^4 := by
    simp only [s,card_product,Nat.card_Icc,show 2*r+1-1=2*r by omega,card_range]
    push_cast
    calc
      _ ≤ 2*(r:ℝ) * (2*r) := by gcongr; linarith
      _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_right
          (show 4 ≤ (r:ℝ)^2 by nlinarith) (sq_nonneg (r:ℝ))]
  refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (r:ℝ)^(-(M+4)))).trans_eq ?_
  rw [← Real.rpow_natCast,← Real.rpow_add hr₀]
  congr 1
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct
end
