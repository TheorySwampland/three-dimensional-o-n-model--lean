module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Endpoint.Cut
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Mass

/-! Recover the later means on the surviving slots, including the distinguished label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last

open MeasureTheory Matrix Finset Report Ladder Endpoint


open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R k d : ℕ}
    {B : Control.Board μ s w R K J} {j : Fin K} {ξ : Record K}
    {f : ℕ → Record K → Prop} {a δ : ℝ}

def scale (a v : ℝ) := 32 * (a+2) * v

private theorem absorb (ha : 0 ≤ a) (hd : 0 < d) (hd' : d ≤ 3) (v u : ℝ) :
    16 * ((d.factorial:ℝ) * (v^d)^2 * (8 * ((a+2)*u)^2)) ≤ (u * scale a v ^ d)^2 := by
  have hf : (d.factorial:ℝ) ≤ 6 := by
    exact_mod_cast (Nat.factorial_le hd').trans (show Nat.factorial 3 ≤ 6 by decide)
  have h₁ : 1 ≤ 32 * (a+2) := by linarith
  have h₂ : 32 * (a+2) ≤ (32 * (a+2))^d := le_self_pow₀ h₁ hd.ne'
  have h₃ : 16 * (d.factorial:ℝ) * 8 ≤ 32^2 := by linarith
  calc
    _ = 16 * (d.factorial:ℝ) * 8 * ((a+2)^2 * (u * v^d)^2) := by ring
    _ ≤ 32^2 * ((a+2)^2 * (u * v^d)^2) := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = (32*(a+2))^2 * (u * v^d)^2 := by ring
    _ ≤ ((32*(a+2))^d)^2 * (u * v^d)^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h₂ 2) (sq_nonneg _)
    _ = _ := by rw [scale,mul_pow _ v]; ring

theorem mass {Y : Type} [Fintype Y] (h : Ratio B.T j.val k ξ)
    (hL : 3 < B.Λ.L) (hJ : 3 ≤ J) (ha : 0 ≤ a) (hb : B.inside f a δ j ξ)
    (hd : 0 < d) (hd' : d ≤ 3) (I : Mark R) (X : Y → ℝ) (e : Y ≃ (Fin d → ↥(slab s w R)))
    (hX : ∀ x, X x ≠ 0 → Marked (I.label s w) (e x) ∧
      (∀ i, count B.site (e x i) (j.val+1) < B.m) ∧
      X x = meanAt B.T B.Q j k ξ ⟨d,e x⟩) :
    ∑ x, X x ^ 2 ≤ (I.size^(δ/2) * scale a B.Λ.v ^ d)^2 := by
  have h₁ := h.lowMass (site := B.site) (m := B.m) B.tame B.Λ (hd'.trans_lt hL)
    (hd'.trans hJ) (I.label s w)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cut ha hb I) (by norm_num)) (by positivity))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 16)).trans
    (absorb ha hd hd' _ _))
  rw [lowMass,← Equiv.sum_comp e,mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : X x = 0
  · rw [hx,zero_pow two_ne_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (by split_ifs <;>
      first | exact alive_nonneg _ _ | exact le_rfl) (sq_nonneg _))
  obtain ⟨hm,ht,he⟩ := hX x hx
  rw [he,ite_eq_left hm,← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (Four.mass_lower hd' ht)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last
end
