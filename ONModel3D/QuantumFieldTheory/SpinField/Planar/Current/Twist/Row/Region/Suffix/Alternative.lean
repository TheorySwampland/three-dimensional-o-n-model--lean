module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix.Backward

/-! A dichotomy at the same middle radius. The upper endpoint
of the time comparison is near it, whereas the upper endpoint
for a loss comparison must be farther away. The two choices
use the same set of lower records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix

open Filter NonGaussian.Budget
open Scaling.Thermal.Length.Marked.Series (indices)

variable {a q x : ℕ → ℝ} {E : Set ℕ} {B J b n : ℕ} {p α C ε : ℝ}

theorem select (hB : 1 ≤ B) (hJ : 1 ≤ J) (ht : Time a q E ε B b) (hl : Loss a q E ε) :
    ∃ W : ℕ, 1 ≤ W ∧ ∀ᶠ M : ℕ in atTop, ∃ A : ℝ, ∀ᶠ j : ℕ in atTop, j ∈ candidates E B J M →
      ∃ z ∈ shifted E b, j ≤ z ∧ z ≤ j+W*M ∧
        a z ≤ max A (a j - 1/60*(M:ℝ)) := by
  let W := J + J*near B J 1 + J*far B J 1 + b + 1
  refine ⟨W,by unfold W; omega,?_⟩
  filter_upwards [ht W,hl W,eventually_ge_atTop 10] with M h₁ h₂ hM
  obtain ⟨A,h₁⟩ := h₁
  obtain ⟨D,h₂⟩ := h₂
  refine ⟨max A D,?_⟩
  filter_upwards [h₁,h₂] with j htime hloss hj
  obtain ⟨hj,i,hi,k,hk,t,ht,hk₀,hk₁,hi₀,hi₁,ht₀,ht₁⟩ := witnesses hj
  have hw : W*M = J*M + J*near B J M + J*far B J M + b*M + M := by
    unfold W far near
    ring
  have hm := Nat.le_mul_of_pos_right b (by omega : 0 < M)
  have h₀ : M ≤ near B J M :=
    (Nat.le_mul_of_pos_left _ hJ).trans (Nat.le_mul_of_pos_left _ hB)
  have h₃ : near B J M ≤ J*near B J M := Nat.le_mul_of_pos_left _ hJ
  rw [show 1/60*(M:ℝ) = (M:ℝ)/60 by ring]
  rcases le_or_gt (q j) (ε*q i) with hq|hq
  · refine ⟨t,Or.inl ht,by omega,by omega,?_⟩
    refine (hloss hj i hi t ht (by omega) (by unfold far at ht₀; omega)
      (by omega) (by unfold far at ht₀; omega) hq).trans (max_le_max (le_max_right ..) le_rfl)
  refine ⟨k+b,Or.inr ⟨k,hk,rfl⟩,by omega,by omega,?_⟩
  have hd : B*(k-j) ≤ near B J M := Nat.mul_le_mul_left B (by omega)
  exact (htime hj i hi k hk hk₀ (by omega) (by omega) hq).trans
    (max_le_max (le_max_left ..) le_rfl)


theorem capped (hg : Growth x C) (hp : 0 ≤ p) (hα : 0 < α)
    (hB : 1 ≤ B) (ht : Time a q (indices x p) ε B b)
    (hl : Loss a q (indices x p) ε) (hd : Drift a (shifted (indices x p) b)) :
    ∃ U : ℝ, ∀ n, IsRecord x (p+α) n → a n ≤ U := by
  obtain ⟨γ,hγ,J,hJ,hden⟩ := dense hg hp hα
  obtain ⟨W,hW,hs⟩ := select hB hJ ht hl
  refine accumulate hγ (by norm_num : (0:ℝ) < 1/60) hW (IsRecord x (p+α))
    (candidates (indices x p) B J) (hden B) (Or.inl ?_) hd hs
  intro i hi
  rw [show i = 0 by omega]

theorem closest (hα : 0 < α) (x : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    ∃ m ≤ n, IsRecord x p m ∧ IsRecord x (p+α) m ∧
      ∀ D : ℝ, (∀ i ≤ n, x i - (p+2*α)*i ≤ x n - (p+2*α)*n + D) →
        α * ((n:ℝ)-m) ≤ D := by
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image (Finset.Iic n)
    (fun i => x i - (p+α)*i) ⟨n,Finset.mem_Iic.mpr le_rfl⟩
  have hmn := Finset.mem_Iic.mp hm
  have he : IsRecord x (p+α) m := fun i hi => hmax i (Finset.mem_Iic.mpr (hi.trans hmn))
  refine ⟨m,hmn,?_,he,?_⟩
  · intro i hi
    linarith only [he i hi,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hα.le]
  intro D hD
  linarith only [hD _ hmn,hmax n (Finset.mem_Iic.mpr le_rfl)]

theorem approximate (hg : Growth x C) (hp : 0 ≤ p) (hα : 0 < α)
    (hB : 1 ≤ B) (ht : Time a q (indices x p) ε B b)
    (hl : Loss a q (indices x p) ε) (hd : Drift a (shifted (indices x p) b))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ U : ℝ, ∀ n, ∀ D : ℝ,
      (∀ i ≤ n, x i - (p+2*α)*i ≤ x n - (p+2*α)*n + D) →
      a n ≤ U + τ*D := by
  obtain ⟨V,hV⟩ := capped hg hp hα hB ht hl hd
  obtain ⟨R,hR⟩ := hd (τ*α) (mul_pos hτ hα)
  refine ⟨V+R,fun n D hD => ?_⟩
  obtain ⟨m,hm,he,he',hd'⟩ := closest hα x p n
  refine (hR m (Or.inl he) n hm).trans (add_le_add (add_le_add (hV m he') le_rfl) ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd' D hD) hτ.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix
end
