module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Position
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two fragments of a cut chain omit the active band, including the gap immediately below that mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Metric MeasureTheory
open Volume (Space center dist_center)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Classical

variable {A B : ℝ} {q s : Sphere} {w : Family} {i j : Item}
    {k : ℕ} {S : Finset Space} {z : Space}
variable {v : Family} {m n : ℕ} {t : Spacing} {x y : Point 2}

open Finset

variable {R : ℝ}

theorem cuts (h : Ratio A B) (hk : k ≤ n) (hr : R = t.val * B^k) :
    below B t.val R n = k ∧ within B t.val R n = k+1 := by
  have h₁ : (range (n+1)).filter (fun i => t.val * B^i < R) = range k := by
    ext i
    rw [mem_filter,mem_range,mem_range,hr,mul_lt_mul_iff_right₀ t.property,
      pow_lt_pow_iff_right₀ h.large]
    omega
  have h₂ : (range (n+1)).filter (fun i => t.val * B^i ≤ R) = range (k+1) := by
    ext i
    rw [mem_filter,mem_range,mem_range,hr,mul_le_mul_iff_right₀ t.property,
      pow_le_pow_iff_right₀ h.large]
    omega
  rw [below,within,h₁,h₂,card_range,card_range]
  exact ⟨rfl,rfl⟩

theorem low_mem_iff (h : Ratio A B) (hs : s.2.val = t.val*B^k) :
    (s,Sum.inr (s.1,t,n)) ∈ lowSet ↔ 0 < k := by
  change radius (s.1-s.1) + t.val < s.2.val ↔ _
  rw [radial_zero,zero_add,hs]
  simpa only [pow_zero,mul_one] using
    (show t.val*B^0 < t.val*B^k ↔ 0 < k by
      rw [mul_lt_mul_iff_right₀ t.property,pow_lt_pow_iff_right₀ h.large])

theorem high_mem_iff (h : Ratio A B) (hs : s.2.val = t.val*B^k) :
    (s,Sum.inr (s.1,t,n)) ∈ highSet B ↔ k < n := by
  change s.2.val < radius (s.1-s.1) + t.val*B^n ↔ _
  rw [radial_zero,zero_add,hs,mul_lt_mul_iff_right₀ t.property,pow_lt_pow_iff_right₀ h.large]

theorem step_gap (h : Ratio A B) (hr : 0 < R) : A*R < R*B/A := by
  rw [lt_div_iff₀ h.pos]
  linarith only [mul_lt_mul_of_pos_left h.ratio hr]

theorem MarkAt.low (hm : MarkAt B s k i) (h : Ratio A B) (hp : (s,i) ∈ lowSet) :
    Fragment A B (lowItem B s i) i ∧ Inside A B s (lowItem B s i) ∧
    A*(lowItem B s i).last B = edge A B k s.2.val := by
  obtain ⟨t,n,rfl,hk,hs⟩ := hm
  have hu := (low_mem_iff h hs).mp hp
  have he : s.2.val = t.val * B^(k-1) * B := by
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hu,← hs]
  simp only [lowItem,Sum.map_inr,ite_true,(cuts h hk hs).1]
  refine ⟨⟨rfl,le_rfl,?_,le_rfl,⟨0,by rw [pow_zero,mul_one]; rfl⟩,
    fun h₀ => False.elim (Nat.succ_ne_zero _ h₀),fun _ => Nat.succ_pos _⟩,?_,?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.large.le (by omega : k-1 ≤ n))
      t.property.le
  · change radius (s.1-s.1) + A*(t.val*B^(k-1)) < s.2.val/A
    rw [radial_zero,zero_add,he]
    exact step_gap h (mul_pos t.property (pow_pos h.base _))
  change A*(t.val*B^(k-1)) = _
  rw [edge,ite_eq_right hu.ne',he,mul_div_cancel_right₀ _ h.base.ne']

theorem MarkAt.high (hm : MarkAt B s k i) (h : Ratio A B) (hp : (s,i) ∈ highSet B) :
    Fragment A B (highItem B h.base s i) i ∧ Outside A B s (highItem B h.base s i) ∧
    A*s.2.val < (highItem B h.base s i).hole A := by
  obtain ⟨t,n,rfl,hk,hs⟩ := hm
  have hu := (high_mem_iff h hs).mp hp
  have he : s.2.val*B = t.val*B^(k+1) := by rw [hs,mul_assoc,pow_succ]
  have hf : t.val ≤ t.val*B^(k+1) := le_mul_of_one_le_right t.property.le (one_le_pow₀ h.large.le)
  have hg : A*s.2.val < t.val*B^(k+1)/A := by rw [← he]; exact step_gap h s.2.property
  simp only [highItem,Sum.map_inr,ite_true,(cuts h hk hs).2]
  refine ⟨⟨rfl,hf,?_,div_le_div_of_nonneg_right hf h.pos.le,⟨k+1,rfl⟩,
    fun h₀ => False.elim (Nat.succ_ne_zero _ h₀),fun _ => Nat.succ_pos _⟩,Or.inr ?_,hg⟩
  · change t.val*B^(k+1)*B^(n-(k+1)) ≤ t.val*B^n
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hu]
  change radius (s.1-s.1) + A*s.2.val < t.val*B^(k+1)/A
  rwa [radial_zero,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
