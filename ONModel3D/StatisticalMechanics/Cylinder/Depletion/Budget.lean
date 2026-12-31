module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Geometry

/-! The density for the long steps is fixed first. With their length
fixed, the unit steps cost a vanishing fraction of the block diameter.
The remaining error involves only the six excesses. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion

open PhaseDiagram

variable {I : Type} [AddCommGroup I] {β h t δ C ε : ℝ} {n d : ℕ}
    {p : Site →+ I} {a : I → ℝ}

private theorem combine {x y A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : x ≤ δ * d * (box (3*n)).card + A) (hy : y ≤ C * (box (3*n)).card + B)
    (hd : 1 ≤ d) (hdn : d ≤ n) (hC : d * C ≤ δ * n) :
    (2*n:ℝ)/d * x + d*y ≤
      3*δ*n*(box (3*n)).card + 2*n*(A+B) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp := zero_lt_one.trans_le hd'
  have h₁ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (2*n:ℝ)/d)
  have h₂ := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg d : (0:ℝ) ≤ d)
  have h₃ := mul_le_mul_of_nonneg_right (div_le_self (by positivity : (0:ℝ) ≤ 2*n) hd') hA
  have h₄ := mul_le_mul_of_nonneg_right (show (d:ℝ) ≤ 2*n from
    (Nat.cast_le.mpr hdn).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) one_le_two)) hB
  have h₅ := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) (box (3*n)).card)
  have he : (2*n:ℝ) / d * (δ * d * (box (3*n)).card) = 2*δ*n*(box (3*n)).card := by
    field_simp
  rw [mul_add,he] at h₁
  linarith only [h₁,h₂,h₃,h₄,h₅]

private theorem charges (hd : 1 ≤ d) (hdn : d ≤ n) (hC : d * C ≤ δ * n)
    (β t : ℝ) (p : Site →+ I) (i : I) (a : I → ℝ) :
    ∑ k : Fin 3, ((2*n:ℝ) / d * bill β t n d k (read p i a) +
      (d:ℝ) * bill β t n 1 k (read p i a)) ≤
      9*δ*n*(box (3*n)).card + 2*n*loss β t n d p i δ C a := by
  have hu (k : Fin 3) (m : ℕ) (w : ℝ) :
      bill β t n m k (read p i a) ≤ w * (box (3*n)).card + excess β t n m k p i w a := by
    rw [add_comm,← sub_le_iff_le_add]
    exact le_max_left ..
  have hh (k : Fin 3) := combine (A := excess β t n d k p i (δ*d) a)
    (B := excess β t n 1 k p i C a) (le_max_right ..) (le_max_right ..)
    (hu k d (δ*d)) (hu k 1 C) hd hdn hC
  refine (Finset.sum_le_sum fun k _ => hh k).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,loss]
  push_cast
  ring

private theorem volume_price {z : ℝ} (hz : 0 ≤ z) (hn : 1 ≤ n)
    (hδ : 0 < δ) (hε : 1000000*δ ≤ ε) :
    (box (2*n)).card * (9*δ*n*(box (3*n)).card + 2*n*z) ≤
      (ε/2)*(n:ℝ)^7 + 250*(n:ℝ)^7*z := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc (k : ℕ) : ((box (k*n)).card:ℝ) ≤ ((2*k+1:ℝ)*n)^3 := by
    rw [Pressure.box_card]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hn']) 3
  have hx := (hc 2).trans_eq (show ((2*((2:ℕ):ℝ)+1)*n)^3 = 125*n^3 by norm_num; ring)
  have hy := (hc 3).trans_eq (show ((2*((3:ℕ):ℝ)+1)*n)^3 = 343*n^3 by norm_num; ring)
  rw [mul_add]
  refine add_le_add ?_ ?_
  · have hh := mul_le_mul hx (mul_le_mul_of_nonneg_left hy
      (by positivity : 0 ≤ 9*δ*n)) (by positivity) (by positivity)
    have he : 385875 * δ ≤ ε / 2 := by linarith only [hε,hδ]
    exact hh.trans ((show 125*(n:ℝ)^3 * (9*δ*n * (343*n^3)) = 385875*δ*n^7 by ring).trans_le
      (mul_le_mul_of_nonneg_right he (by positivity)))
  · have hh := mul_le_mul_of_nonneg_right hx (show 0 ≤ (2*n:ℝ)*z by positivity)
    refine hh.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn' (by decide : 4 ≤ 7))
        (by norm_num : (0:ℝ) ≤ 250)) hz))
    ring

variable [Fintype I] [DecidableEq I]

theorem budget (hβ : 0 < β) (hh : 0 < h) (ht : 0 ≤ t)
    (hp : Set.InjOn p (box (5*n) : Set Site)) (ha : a ∈ Set.Icc 0 1)
    (hd : 1 ≤ d) (hdn : d ≤ n) (hC : d * C ≤ δ * n)
    (hδ : 0 < δ) (hε : 1000000*δ ≤ ε) (i : I) :
    variation β h t p i n a ≤
      (ε/2)*(n:ℝ)^7 + 250*(n:ℝ)^7*loss β t n d p i δ C a :=
  (variation_le hβ hh ht hp ha hd hdn i).trans
    ((mul_le_mul_of_nonneg_left (charges hd hdn hC β t p i a) (Nat.cast_nonneg _)).trans
      (volume_price (loss_nonneg ..) (hd.trans hdn) hδ hε))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion
