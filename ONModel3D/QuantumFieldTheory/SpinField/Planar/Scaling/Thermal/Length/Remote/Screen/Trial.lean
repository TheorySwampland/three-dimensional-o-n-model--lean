module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Repeat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Peak

/-! Count separated trials by following the product of two
consecutive box sums. A failed annulus costs one binary digit.
A successful one pays for the whole interval it occupies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

open Critical
open Current.Twist.Row.Displace (separated)
open Current.Twist.Row.Jump (annulus_inner portionInner)

def pair (β : Band) (k : ℕ) : ℝ :=
  X β (18 * 2^k) * X β (18 * 2^(k+1))

def height : ℕ := Nat.ceil (36^2 * slidingConstant : ℝ)

variable {β : Band} {j d : ℕ}

theorem pair_pos (β : Band) (j : ℕ) : 0 < pair β j :=
  mul_pos (positive (in_band β.property) _) (positive (in_band β.property) _)

theorem height_le : 36^2 * slidingConstant ≤ (2:ℝ)^height := by
  refine (Nat.le_ceil _).trans ?_
  change (height:ℝ) ≤ (2:ℝ)^height
  have hn := Nat.lt_two_pow_self (n := height)
  exact_mod_cast hn.le

theorem slide (β : Band) {r L : ℕ} (hr : 1 ≤ r) (hL : 1 ≤ L) (hm : L ≤ 36) :
    X β (L*r) ≤ (2:ℝ)^height * X β r := by
  have hb := in_band β.property
  refine (Current.Twist.Row.Jump.scale hb hr hL).trans (mul_le_mul_of_nonneg_right
    (le_trans ?_ height_le) (positive hb r).le)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm) _) slidingConstant_pos.le

theorem pair_step (β : Band) (j : ℕ) :
    pair β (j+1) ≤ (2:ℝ)^height * pair β j := by
  have hh := slide β (show 1 ≤ 18*2^j by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
    (by decide : 1 ≤ 4) (by decide)
  rw [show 4*(18*2^j) = 18*2^(j+1+1) by ring] at hh
  unfold pair
  exact (mul_le_mul_of_nonneg_left hh (positive (in_band β.property) _).le).trans_eq (by ring)

theorem pair_slow (h : ¬ Inner β portionInner (2^j)) :
    pair β (j+1) ≤ 2 * pair β j := by
  have hh := le_of_not_ge (show ¬ 2 * X β (18*2^j) ≤ X β (72*2^j)
    from fun he => h (annulus_inner (one_le_pow₀ one_le_two) he))
  rw [show 72*2^j = 18*2^(j+1+1) by ring] at hh
  unfold pair
  exact (mul_le_mul_of_nonneg_left hh (positive (in_band β.property) _).le).trans_eq (by ring)

theorem pair_upper (β : Band) (j d : ℕ) :
    pair β (j+d) ≤ (2:ℝ)^(height*d) * pair β j := by
  induction d with
  | zero => simp
  | succ d ih =>
    refine (pair_step β (j+d)).trans
      ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_)
    rw [Nat.mul_succ,pow_add]
    ring

theorem pair_peak (hp : Weak.Peak β (j+d)) :
    (2:ℝ)^(2*d) * pair β j ≤ (2:ℝ)^(2*height) * pair β (j+d) := by
  have hb := in_band β.property
  have he := hp j (by omega)
  unfold Weak.quotient at he
  push_cast at he
  have hx : (2:ℝ)^d * X β (2^j) ≤ X β (2^(j+d)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at he
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^j by positivity)
    simpa only [pow_add,mul_assoc,mul_left_comm,mul_comm] using he
  have h₀ : (2:ℝ)^d * X β (18*2^j) ≤ (2:ℝ)^height * X β (18*2^(j+d)) := by
    refine (mul_le_mul_of_nonneg_left (slide β (r := 2^j) (one_le_pow₀ one_le_two)
      (by decide : 1 ≤ 18) (by decide)) (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hx.trans (mono hb (by omega))) (by positivity)
  have h₁ : (2:ℝ)^d * X β (18*2^(j+1)) ≤ (2:ℝ)^height * X β (18*2^(j+d+1)) := by
    rw [show 18*2^(j+1) = 36*2^j by ring]
    refine (mul_le_mul_of_nonneg_left (slide β (r := 2^j) (one_le_pow₀ one_le_two)
      (by decide : 1 ≤ 36) (by decide)) (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hx.trans (mono hb (by rw [pow_succ]; omega))) (by positivity)
  have hi := mul_le_mul h₀ h₁
    (mul_nonneg (by positivity) (positive hb _).le)
    (mul_nonneg (by positivity) (positive hb _).le)
  unfold pair
  rw [two_mul d,two_mul height,pow_add (2:ℝ) d d,pow_add (2:ℝ) height height]
  convert hi using 1 <;> ring

def trials (β : Band) (l u v : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  separated L ∧ ∀ z ∈ L,
    u ≤ z.2 ∧ z.2+l ≤ z.1 ∧ z.1 ≤ v ∧ Inner β portionInner (2^z.1)

def price (l : ℕ) := height * (l+1)

theorem pack (β : Band) (l u d : ℕ) :
    ∃ L, trials β l u (u+d) L ∧
      pair β (u+d) ≤ (2:ℝ)^(d + price l * (L.length+1)) * pair β u := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd : d ≤ l
    · refine ⟨[],⟨List.Pairwise.nil,by simp⟩, (pair_upper β u d).trans ?_⟩
      refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two ?_) (pair_pos β u).le
      simp only [List.length_nil,zero_add,mul_one,price]
      exact (Nat.mul_le_mul_left height (by omega : d ≤ l+1)).trans (by omega)
    obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨d-1,by omega⟩
    by_cases h : Inner β portionInner (2^(u+k))
    · obtain ⟨L,⟨hs,ht⟩,he⟩ := ih (k-l) (by omega)
      let z := (u+k,u+(k-l))
      refine ⟨L ++ [z],⟨?_,?_⟩,?_⟩
      · refine List.pairwise_append.mpr ⟨hs,by simp,?_⟩
        intro y hy w hw
        rw [List.mem_singleton.mp hw]
        exact (ht y hy).2.2.1
      · intro y hy
        rcases List.mem_append.mp hy with hy|hy
        · obtain ⟨h₀,h₁,h₂,h₃⟩ := ht y hy
          exact ⟨h₀,h₁,by omega,h₃⟩
        rw [List.mem_singleton.mp hy]
        exact ⟨by dsimp [z]; omega,by dsimp [z]; omega,by dsimp [z]; omega,h⟩
      rw [show u+(k+1) = u+(k-l)+(l+1) by omega]
      refine (pair_upper β (u+(k-l)) (l+1)).trans
        ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
      rw [← mul_assoc,← pow_add]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two ?_) (pair_pos β u).le
      rw [List.length_append,List.length_singleton,Nat.mul_succ (price l) (L.length+1)]
      unfold price
      omega
    obtain ⟨L,⟨hs,ht⟩,he⟩ := ih k (by omega)
    refine ⟨L,⟨hs,?_⟩,(pair_slow h).trans
      ((mul_le_mul_of_nonneg_left he zero_le_two).trans_eq ?_)⟩
    · intro y hy
      obtain ⟨h₀,h₁,h₂,h₃⟩ := ht y hy
      exact ⟨h₀,h₁,by omega,h₃⟩
    rw [show k+1+price l*(L.length+1) = k+price l*(L.length+1)+1 by omega,pow_succ]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen
end
