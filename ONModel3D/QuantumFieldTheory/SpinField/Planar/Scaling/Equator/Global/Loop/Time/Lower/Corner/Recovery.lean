module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Corner.Merge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A rectangular time strip for signed samples supported by both coordinate readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Corner

open Filter

variable {a b d p η : ℝ} {N : ℕ}

/-- One reading of each translated insertion, with all positive planar displacements. -/
abbrev Table := ℕ → ℕ → ℤ → ℂ

def Reads (a b p η : ℝ) (N : ℕ) (S : Table) : Prop :=
  ∃ F : Triple → ℂ, Tube p F ∧
    ∀ (i j : ℕ) (l : ℤ), l ≠ 0 → l.natAbs < N →
      ‖F (node a b N i j l) - S i j l‖ ≤ Real.exp (-(2*a*η)*(N:ℝ))

/-- The profile is independent of the angular readings and the prepared vectors. -/
def RecoveryOn (a b d p η h γ C : ℝ) (N : ℕ) : Prop :=
  ∀ S : Table, Reads a b p η N S → Reads b a p η N (Function.swap S) →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s : ℂ, |s.re| ≤ h → |s.im| ≤ d → ‖f s‖ ≤ 1) ∧
      ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ ⌊h*(N:ℝ)⌋₊ →
        ‖f ((l:ℂ)/N) - S 0 0 l‖ ≤ C*Real.exp (-γ*(N:ℝ))

private theorem error {g G : ℝ} (h : g ≤ G) (N : ℕ) :
    Real.exp (-G*(N:ℝ)) ≤ Real.exp (-g*(N:ℝ)) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))

theorem recovery (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (h : d < distance a b) :
    ∃ p : ℝ, 1 < p ∧ ∀ η : ℝ, 0 < η →
      ∃ h γ C : ℝ, 0 < h ∧ h ≤ 1/2 ∧ 0 < γ ∧ 0 < C ∧
        ∀ᶠ N : ℕ in atTop, RecoveryOn a b d p η h γ C N := by
  obtain ⟨p,hp,hjoin⟩ := merge ha hb hd h
  refine ⟨p,hp,fun η hη => ?_⟩
  let δ := min a b * η
  have hδ : 0 < δ := mul_pos (lt_min ha hb) hη
  have hx : 2*δ ≤ 2*a*η := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hη.le) zero_le_two
  have hy : 2*δ ≤ 2*b*η := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hη.le) zero_le_two
  obtain ⟨t,γ,C,ht,ht',hγ,hC,hj⟩ := hjoin δ hδ
  have hi : Tendsto (fun N : ℕ => Real.exp (δ*(N:ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
  refine ⟨t,min γ δ,C+1,ht,ht',lt_min hγ hδ,by positivity,?_⟩
  filter_upwards [hj,hi.eventually_ge_atTop 2,eventually_gt_atTop (0:ℕ)] with N hN h2 hNpos
  have hn : 0 < (N:ℝ) := by exact_mod_cast hNpos
  have hl (l : ℕ) (h₁ : (l:ℝ) ≤ (1/2)*(N:ℝ)) : l < N := by
    exact_mod_cast h₁.trans_lt (mul_lt_of_lt_one_left hn (by norm_num))
  intro S hx' hy'
  obtain ⟨F,hF,hf⟩ := hx'
  obtain ⟨G,hG,hg⟩ := hy'
  have hag : agree a b δ N F G := by
    intro i j l h₁ h₂
    have ht₁ : (l:ℤ) ≠ 0 := by omega
    have ht₂ : (l:ℤ).natAbs < N := by simpa only [Int.natAbs_natCast] using hl l h₂
    have hs := (hf i j _ ht₁ ht₂).trans (error hx N)
    have hs' := (hg j i _ ht₁ ht₂).trans (error hy N)
    rw [norm_sub_rev] at hs'
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hs hs').trans ?_)
    rw [← two_mul]
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  obtain ⟨f,hf',hb',he⟩ := hN F G hF hG hag
  refine ⟨f,hf',hb',fun l h₁ h₂ => ?_⟩
  have hlo := (Nat.cast_le.mpr h₂).trans (Nat.floor_le (mul_nonneg ht.le hn.le))
  have hlt := hl l.natAbs (hlo.trans (mul_le_mul_of_nonneg_right ht' hn.le))
  have hnorm : ‖(l:ℂ)/N‖ ≤ t := by
    rw [norm_div,Complex.norm_intCast,Complex.norm_natCast,div_le_iff₀ hn]
    simpa only [← Int.cast_natCast (R := ℝ) l.natAbs,Int.natCast_natAbs,Int.cast_abs] using hlo
  have h₃ := he _ hnorm
  have h₄ := hg 0 0 _ h₁ hlt
  simp only [node,Nat.cast_zero,zero_div,add_zero,Function.swap] at h₄
  rw [add_mul,one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (h₃.trans (mul_le_mul_of_nonneg_left (error (min_le_left _ _) N) hC.le))
      (h₄.trans (error ?_ N)))
  exact (min_le_right _ _).trans ((by linarith only [hδ] : δ ≤ 2*δ).trans hy)

end Corner

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
