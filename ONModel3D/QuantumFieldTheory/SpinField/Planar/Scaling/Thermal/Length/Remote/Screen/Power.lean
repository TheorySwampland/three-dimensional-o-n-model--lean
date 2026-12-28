module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace

/-! The wave slope is fixed before fixing the block length.
With this order of choices the loss on each trial block exceeds
its Lipschitz cost. Both margins absorb only a fixed factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

open NonGaussian.Budget (Segment shortCount longCount)
open NonGaussian.Height.Wave (U U_pos)
open Current.Twist.Row.Displace (discount discount_lt discount_pos)

def rate (M : ℕ) : ℝ := 12 / (M:ℝ)^2

structure Small (M : ℕ) : Prop where
  plenty : 1000 ≤ M
  gain : rate M + Real.log discount < 0

theorem small : ∃ M, Small M := by
  let b := -Real.log discount
  have hd := Real.log_neg discount_pos discount_lt
  have hb : 0 < b := neg_pos.mpr hd
  obtain ⟨M,hm⟩ := exists_nat_gt (max 1000 (12/b))
  obtain ⟨hM,h⟩ := max_lt_iff.mp hm
  have hM' : (1:ℝ) ≤ M := by linarith only [hM]
  have hp : (0:ℝ) < M := zero_lt_one.trans_le hM'
  have hw : rate M < b := by
    apply (div_lt_iff₀ (by positivity : 0 < (M:ℝ)^2)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hb).mp (h.trans_le (le_self_pow₀ hM' (by decide : 2 ≠ 0)))
  unfold b at hw
  exact ⟨M,by exact_mod_cast hM.le,by linarith only [hw]⟩

variable {M i j k l m r u v : ℕ} {β : Band} {J : List Segment} {ε : ℝ}

theorem Sequence.factor (h : Sequence β l m k u v J) (ε : ℝ) (M : ℕ) :
    U ε M J = Real.exp (rate M * J.length) := by
  have hs : shortCount J = J.length := by
    have hs : J.filter (fun e => !e.long) = J := List.filter_eq_self.mpr (fun e he => by simp [h.short e he])
    exact congrArg List.length hs
  have hl : longCount J = 0 := by
    have hl : J.filter (·.long) = [] := List.filter_eq_nil_iff.mpr (fun e he => by simp [h.short e he])
    exact congrArg List.length hl
  simp [U,hl,hs,rate]

def exponent (M k : ℕ) :=
  -(rate M + Real.log discount) / (((capacity k:ℝ)+1) * Real.log 2)

def allowance (M k r : ℕ) :=
  2*6*64*12 * Real.exp ((reserve k r : ℝ) * Real.log 2 * exponent M k)

theorem Small.positive (h : Small M) (k : ℕ) : 0 < exponent M k :=
  div_pos (neg_pos.mpr h.gain)
    (mul_pos (by positivity) (Real.log_pos (one_lt_two : (1:ℝ) < 2)))

theorem allowance_pos (M k r : ℕ) : 0 < allowance M k r := by
  unfold allowance
  positivity

theorem Small.budget (h : Small M) (hJ : Sequence β l m k u v J)
    (hL : i-j ≤ reserve k r + capacity k * J.length) (ε : ℝ) :
    2 * 6 * (64 * (12 * U ε M J)) * discount^J.length ≤
      allowance M k r * ((2:ℝ)^j/2^i)^(exponent M k) := by
  have h₀ := Real.log_pos (one_lt_two : (1:ℝ) < 2)
  have ha := h.positive k
  have hd := discount_pos
  have he : ((capacity k:ℝ)+1) * Real.log 2 * exponent M k =
      -(rate M + Real.log discount) := by
    unfold exponent
    field_simp
  have hh : (i:ℝ) ≤ (j:ℝ) + reserve k r + ((capacity k:ℝ)+1) * J.length := by
    exact_mod_cast
      (show i ≤ j + reserve k r + (capacity k + 1) * J.length by rw [Nat.add_mul,one_mul]; omega)
  have hc := mul_le_mul_of_nonneg_right hh (mul_pos h₀ ha).le
  unfold allowance
  rw [show 2 * 6 * (64 * (12 * U ε M J)) * discount^J.length =
    2*6*64*12 * (U ε M J * discount^J.length) by ring,mul_assoc (2*6*64*12:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply (Real.log_le_log_iff (mul_pos (U_pos ..) (by positivity)) (by positivity)).mp
  rw [Real.log_mul (U_pos ..).ne' (by positivity),Real.log_mul (by positivity)
      (by positivity),hJ.factor ε M,Real.log_exp,Real.log_exp,Real.log_pow,
      Real.log_rpow (by positivity),Real.log_div (by positivity) (by positivity),
      Real.log_pow,Real.log_pow]
  linarith only [hc,congrArg (fun z : ℝ => z * J.length) he]


open Current.Twist.Row.Displace (Window exists_window)
open Current.Twist.Row.Jump (portionInner portionInner_pos)
open Current.Twist.Row.Surface.Short (strength)

structure Settings (l : ℕ) where
  H : ℕ
  M : ℕ
  k : ℕ
  m : ℕ
  w : ℕ
  r : ℕ
  radius : 12 ≤ H
  slow : Small M
  width : M+20 ≤ k
  many : 2 * (price w * m) ≤ k
  fit : l+5 ≤ 2^r
  rim : H+5 ≤ 2^r
  outside : 1000 ≤ 2^r
  tiny : 3 ≤ Current.Twist.Row.Surface.Short.small M * (2:ℝ)^r
  trial : Window portionInner H ((H:ℝ)+1) 7 (strength M) m w

theorem settings (l : ℕ) : Nonempty (Settings l) := by
  obtain ⟨M,hM⟩ := small
  obtain ⟨H,hH,hw⟩ := exists_window portionInner_pos
  have hp : 0 < Current.Twist.Row.Surface.Short.small M :=
    div_pos (Current.Twist.Row.Surface.Short.positive hM.plenty) (by norm_num)
  have hm : strength M ∈ Set.Ioc (0:ℝ) (1/10000) :=
    ⟨Current.Twist.Row.Surface.Short.positive hM.plenty,
      (le_add_of_nonneg_left hp.le).trans (Current.Twist.Row.Surface.Short.bound hM.plenty)⟩
  obtain ⟨m,w,_,_,ht⟩ := hw ((H:ℝ)+1) le_rfl 7 (by norm_num) (strength M) hm
  let k := max (M+20) (2 * (price w * m))
  let C := Nat.ceil (3 / Current.Twist.Row.Surface.Short.small M)
  let r := Nat.log 2 (l + H + C + 1000) + 1
  have hr : l + H + C + 1000 < 2^r := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hc : C ≤ 2^r := by omega
  refine ⟨⟨H,M,k,m,w,r,hH,hM,le_max_left ..,le_max_right ..,by omega,by omega,by omega,?_,ht⟩⟩
  rw [mul_comm]
  apply (div_le_iff₀ hp).mp
  exact (Nat.le_ceil _).trans (show (C:ℝ) ≤ 2^r by exact_mod_cast hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen
end
