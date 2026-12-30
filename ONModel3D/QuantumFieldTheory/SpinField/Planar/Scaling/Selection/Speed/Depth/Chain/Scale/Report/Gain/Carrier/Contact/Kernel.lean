module

public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! The sum of four points of a symmetric interval has a Lipschitz
density. Its autocorrelation differs from the value at zero by at most
the square of the shift over the length of the interval. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Finset

/-- The indicator of a symmetric interval. -/
@[expose] def slot (n : ℕ) (x : ℤ) : ℝ := if -(n:ℤ) ≤ x ∧ x ≤ n then 1 else 0

/-- The density of the sum of four points, times the length of the interval. -/
@[expose] def dense (n : ℕ) (s : ℤ) : ℝ := ((2*n+1:ℝ)^3)⁻¹ *
  ∑ a ∈ Icc (-(n:ℤ)) n, ∑ b ∈ Icc (-(n:ℤ)) n, ∑ c ∈ Icc (-(n:ℤ)) n, slot n (s-a-b-c)

/-- The autocorrelation of the density. -/
@[expose] def overlap (n : ℕ) (t : ℤ) : ℝ :=
  ∑ s ∈ Icc (-((4*n : ℕ):ℤ)) (4*n : ℕ), dense n s * dense n (s+t)

theorem slot_nonneg (n : ℕ) (x : ℤ) : 0 ≤ slot n x := by
  unfold slot
  split_ifs <;> norm_num

theorem slot_le (n : ℕ) (x : ℤ) : slot n x ≤ 1 := by
  unfold slot
  split_ifs <;> norm_num

private theorem card_side (n : ℕ) : ((Icc (-(n:ℤ)) n).card : ℝ) = 2*n+1 := by
  rw [Int.card_Icc]
  have h : ((n:ℤ)+1-(-(n:ℤ))).toNat = 2*n+1 := by omega
  rw [h]
  push_cast
  ring

theorem dense_nonneg (n : ℕ) (s : ℤ) : 0 ≤ dense n s :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => slot_nonneg _ _)

theorem dense_le (n : ℕ) (s : ℤ) : dense n s ≤ 1 := by
  have h₁ : ∑ a ∈ Icc (-(n:ℤ)) n, ∑ b ∈ Icc (-(n:ℤ)) n, ∑ c ∈ Icc (-(n:ℤ)) n, slot n (s-a-b-c) ≤
      ∑ _a ∈ Icc (-(n:ℤ)) n, ∑ _b ∈ Icc (-(n:ℤ)) n, ∑ _c ∈ Icc (-(n:ℤ)) n, (1:ℝ) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => slot_le _ _
  simp only [sum_const,nsmul_eq_mul,card_side,mul_one] at h₁
  have h₂ : (0:ℝ) < 2*n+1 := by positivity
  unfold dense
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith only [h₁,show (2*(n:ℝ)+1)*((2*n+1)*(2*n+1)) = (2*n+1)^3*1 by ring]

theorem dense_zero {n : ℕ} {s : ℤ} (h : s ∉ Icc (-((4*n : ℕ):ℤ)) (4*n : ℕ)) : dense n s = 0 := by
  unfold dense
  rw [sum_eq_zero,mul_zero]
  intro a ha
  refine sum_eq_zero fun b hb => sum_eq_zero fun c hc => ite_eq_right fun hh => h ?_
  rw [mem_Icc] at ha hb hc ⊢
  push_cast
  constructor <;> omega

private theorem slide (n : ℕ) (y : ℤ) :
    |∑ c ∈ Icc (-(n:ℤ)) n, (slot n (y+1-c) - slot n (y-c))| ≤ 1 := by
  have h : ∑ c ∈ Icc (-(n:ℤ)) n, (slot n (y+1-c) - slot n (y-c)) =
      ∑ i ∈ range (2*n+1), (slot n (y+1+n-(i:ℕ)) - slot n (y+1+n-((i+1 : ℕ):ℤ))) := by
    symm
    refine sum_nbij' (fun i => -(n:ℤ)+i) (fun c => (c+n).toNat) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have := mem_range.mp hi
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro c hc
      have := mem_Icc.mp hc
      exact mem_range.mpr (by omega)
    · intro i _
      omega
    · intro c hc
      have := mem_Icc.mp hc
      omega
    · intro i _
      congr 2 <;> push_cast <;> ring
  rw [h,sum_range_sub' fun i : ℕ => slot n (y+1+n-(i:ℤ)),abs_le]
  have h₁ := slot_nonneg n (y+1+n-((0:ℕ):ℤ))
  have h₂ := slot_nonneg n (y+1+n-((2*n+1:ℕ):ℤ))
  have h₃ := slot_le n (y+1+n-((0:ℕ):ℤ))
  have h₄ := slot_le n (y+1+n-((2*n+1:ℕ):ℤ))
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

private theorem dense_step (n : ℕ) (s : ℤ) : |dense n (s+1) - dense n s| ≤ 1/(2*n+1) := by
  have h₂ : (0:ℝ) < 2*n+1 := by positivity
  have h₁ : |∑ a ∈ Icc (-(n:ℤ)) n, ∑ b ∈ Icc (-(n:ℤ)) n, ∑ c ∈ Icc (-(n:ℤ)) n,
      (slot n (s+1-a-b-c) - slot n (s-a-b-c))| ≤ ∑ _a ∈ Icc (-(n:ℤ)) n, ∑ _b ∈ Icc (-(n:ℤ)) n, (1:ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_))
    have h := slide n (s-a-b)
    simpa only [show s-a-b+1 = s+1-a-b by ring] using h
  simp only [sum_const,nsmul_eq_mul,card_side,mul_one] at h₁
  unfold dense
  rw [← mul_sub]
  simp only [← sum_sub_distrib]
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < ((2*n+1:ℝ)^3)⁻¹)]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq ?_
  field_simp

private theorem dense_move (n k : ℕ) (s : ℤ) : |dense n (s+k) - dense n s| ≤ k/(2*n+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := dense_step n (s+k)
    have h₂ := abs_sub_le (dense n (s+k+1)) (dense n (s+k)) (dense n s)
    push_cast at h₁ ⊢
    rw [← add_assoc,add_div]
    linarith only [ih,h₁,h₂]

theorem dense_lipschitz (n : ℕ) (s t : ℤ) : |dense n (s+t) - dense n s| ≤ |(t:ℝ)|/(2*n+1) := by
  rcases Int.eq_nat_or_neg t with ⟨k,rfl | rfl⟩
  · simpa using dense_move n k s
  · have h := dense_move n k (s-k)
    rw [sub_add_cancel,abs_sub_comm] at h
    simpa [sub_eq_add_neg] using h

theorem overlap_nonneg (n : ℕ) (t : ℤ) : 0 ≤ overlap n t :=
  sum_nonneg fun _ _ => mul_nonneg (dense_nonneg _ _) (dense_nonneg _ _)

private theorem card_wide (n : ℕ) : ((Icc (-((4*n : ℕ):ℤ)) (4*n : ℕ)).card : ℝ) = 8*n+1 := by
  rw [Int.card_Icc]
  have h : (((4*n : ℕ):ℤ)+1-(-((4*n : ℕ):ℤ))).toNat = 8*n+1 := by omega
  rw [h]
  push_cast
  ring

theorem overlap_start (n : ℕ) : overlap n 0 ≤ 4*(2*n+1) := by
  have h : overlap n 0 ≤ ∑ _s ∈ Icc (-((4*n : ℕ):ℤ)) (4*n : ℕ), (1:ℝ) := sum_le_sum fun s _ =>
    (mul_le_mul (dense_le _ _) (dense_le _ _) (dense_nonneg _ _) zero_le_one).trans_eq (one_mul 1)
  rw [sum_const,nsmul_eq_mul,card_wide] at h
  linarith only [h]

theorem overlap_zero {n : ℕ} {t : ℤ} (h : t ∉ Icc (-((8*n : ℕ):ℤ)) (8*n : ℕ)) : overlap n t = 0 := by
  refine sum_eq_zero fun s hs => ?_
  rw [dense_zero (s := s+t),mul_zero]
  intro hh
  apply h
  rw [mem_Icc] at hs hh ⊢
  push_cast at hs hh ⊢
  constructor <;> omega

private theorem finite_dense (n : ℕ) (t : ℤ) : (Function.support fun s => dense n (s+t)).Finite := by
  refine (Icc (-((4*n : ℕ):ℤ)-t) ((4*n : ℕ)-t)).finite_toSet.subset fun s hs => ?_
  have h : s+t ∈ Icc (-((4*n : ℕ):ℤ)) (4*n : ℕ) := by
    by_contra h
    exact hs (dense_zero h)
  rw [mem_Icc] at h
  exact mem_coe.mpr (mem_Icc.mpr ⟨by omega,by omega⟩)

/-- The defect of the autocorrelation is half the mean square difference. -/
theorem overlap_defect (n : ℕ) (t : ℤ) :
    2*(overlap n 0 - overlap n t) = ∑' s : ℤ, (dense n (s+t) - dense n s)^2 := by
  have hz (t : ℤ) : overlap n t = ∑' s : ℤ, dense n s * dense n (s+t) :=
    (tsum_eq_sum fun s hs => by rw [dense_zero hs,zero_mul]).symm
  have hs (t u : ℤ) : Summable fun s : ℤ => dense n (s+u) * dense n (s+t) :=
    summable_of_hasFiniteSupport ((finite_dense n t).subset fun s hs => right_ne_zero_of_mul hs)
  have h₀ : ∑' s : ℤ, dense n (s+t) * dense n (s+t) = overlap n 0 := by
    rw [hz 0]
    simpa only [add_zero,Equiv.coe_addRight] using
      (Equiv.addRight t).tsum_eq fun s => dense n s * dense n s
  have h₁ : ∑' s : ℤ, dense n (s+0) * dense n (s+0) = overlap n 0 := by
    rw [hz 0]
    simp only [add_zero]
  have h₂ : ∑' s : ℤ, dense n (s+0) * dense n (s+t) = overlap n t := by
    rw [hz t]
    simp only [add_zero]
  have h : ∑' s : ℤ, (dense n (s+t) - dense n s)^2 = ∑' s : ℤ, ((dense n (s+t) * dense n (s+t) +
      dense n (s+0) * dense n (s+0)) - 2*(dense n (s+0) * dense n (s+t))) :=
    tsum_congr fun s => by rw [add_zero]; ring
  rw [h,((hs t t).add (hs 0 0)).tsum_sub ((hs t 0).mul_left 2),(hs t t).tsum_add (hs 0 0),
    tsum_mul_left,h₀,h₁,h₂]
  ring

theorem overlap_le (n : ℕ) (t : ℤ) : overlap n t ≤ overlap n 0 := by
  have h := overlap_defect n t
  have h₁ : 0 ≤ ∑' s : ℤ, (dense n (s+t) - dense n s)^2 := tsum_nonneg fun _ => sq_nonneg _
  linarith only [h,h₁]

/-- The autocorrelation is flat at zero to second order. -/
theorem overlap_flat (n : ℕ) (t : ℤ) : overlap n 0 - overlap n t ≤ 4*(2*n+1)*(|(t:ℝ)|/(2*n+1))^2 := by
  let S := Icc (-((4*n : ℕ):ℤ)) (4*n : ℕ)
  let T := S ∪ S.image (· - t)
  have h : ∑' s : ℤ, (dense n (s+t) - dense n s)^2 = ∑ s ∈ T, (dense n (s+t) - dense n s)^2 := by
    refine tsum_eq_sum fun s hs => ?_
    rw [mem_union,not_or] at hs
    rw [dense_zero hs.1,dense_zero fun h => hs.2 (mem_image.mpr ⟨s+t,h,by ring⟩)]
    ring
  have hc : (T.card:ℝ) ≤ 2*(8*n+1) := by
    have h₁ : T.card ≤ S.card + S.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have h₂ : (T.card:ℝ) ≤ S.card + S.card := by exact_mod_cast h₁
    rw [card_wide] at h₂
    linarith only [h₂]
  have hq (s : ℤ) : (dense n (s+t) - dense n s)^2 ≤ (|(t:ℝ)|/(2*n+1))^2 :=
    sq_le_sq' (abs_le.mp (dense_lipschitz n s t)).1 (abs_le.mp (dense_lipschitz n s t)).2
  have h₃ : ∑ s ∈ T, (dense n (s+t) - dense n s)^2 ≤ T.card*(|(t:ℝ)|/(2*n+1))^2 := by
    refine (sum_le_sum fun s _ => hq s).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
  have h₄ := overlap_defect n t
  have h₅ := mul_le_mul_of_nonneg_right hc (sq_nonneg (|(t:ℝ)|/(2*n+1)))
  have h₆ : 0 ≤ (|(t:ℝ)|/(2*n+1))^2 := sq_nonneg _
  rw [h] at h₄
  nlinarith only [h₃,h₄,h₅,h₆]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
