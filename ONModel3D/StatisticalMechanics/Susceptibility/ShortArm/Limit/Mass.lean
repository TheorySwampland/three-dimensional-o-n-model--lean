module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut.Basic

/-! Sum the comparison before normalizing. For records reaching the outer
boundary, both the test and the reference are in the same bounded interval.
The argument includes records of zero mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Limit

open Filter ExternalField
open LeeYang (mean prior)
open ShortArm.Flag (Bond)
open Cut (mass contacts outer)

variable {N : ℕ+} {β h : ℝ} {a j : Fin N} {S Λ : Finset Site} {b w : Profile N}
    {B D : Finset Bond} {F : Pattern N Λ → ℝ} {c C ε t : ℝ} {r R : ℕ}

theorem local_error (hβ : 0 ≤ β) (hF : Continuous F) (hf : ∀ σ, F σ ∈ Set.Icc 0 C)
    (hc : c ∈ Set.Icc 0 C) (hε : 0 ≤ ε) {k : ℕ}
    (hg : k = 0 →
      |mass β a Λ w B D F - c * mass β a Λ w B D (fun _ => 1)| ≤
        ε * mass β a Λ w B D (fun _ => 1)) :
    |mass β a Λ w B D F - c * mass β a Λ w B D (fun _ => 1)| ≤
      ε * mass β a Λ w B D (fun _ => 1) + C * (k * mass β a Λ w B D (fun _ => 1)) := by
  by_cases hk : k = 0
  · simpa only [hk,Nat.cast_zero,zero_mul,mul_zero,add_zero] using hg hk
  have hM := Cut.mass_nonneg (a := a) (Λ := Λ) (w := w) (B := B) (D := D)
    hβ (fun _ => zero_le_one)
  have hl : 0 ≤ mass β a Λ w B D F := Cut.mass_nonneg hβ (fun σ => (hf σ).1)
  have hu : mass β a Λ w B D F ≤ C * mass β a Λ w B D (fun _ => 1) := by
    rw [← Cut.mass_const]
    exact Cut.mass_mono hβ hF continuous_const fun σ => (hf σ).2
  have h₀ := mul_nonneg hc.1 hM
  have h₁ := mul_le_mul_of_nonneg_right hc.2 hM
  have hn : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  refine le_trans (b := C * mass β a Λ w B D (fun _ => 1)) ?_
    (le_add_of_nonneg_of_le (mul_nonneg hε hM) (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hM hn) (hc.1.trans hc.2)))
  exact abs_le.mpr ⟨by linarith only [hl,h₁],by linarith only [hu,h₀]⟩

theorem mixture (hβ : 0 ≤ β) (hF : Continuous F) (hf : ∀ σ, F σ ∈ Set.Icc 0 C)
    (hc : c ∈ Set.Icc 0 C) (hε : 0 ≤ ε) (k : Finset Bond → ℕ)
    (hg : ∀ D ⊆ B, k D = 0 →
      |mass β a Λ w B D F - c * mass β a Λ w B D (fun _ => 1)| ≤
        ε * mass β a Λ w B D (fun _ => 1))
    (ht : ∑ D ∈ B.powerset, (k D:ℝ) * mass β a Λ w B D (fun _ => 1) ≤
      t * LeeYang.partition (action β Λ w 0)) :
    |mean (action β Λ w 0) F - c| ≤ ε + C*t := by
  have hz := LeeYang.partition_pos (Mixed.continuous_action β Λ w 0)
  let m (D) := mass β a Λ w B D (fun _ => 1)
  let f (D) := mass β a Λ w B D F
  have hu : ∑ D ∈ B.powerset, m D = LeeYang.partition (action β Λ w 0) := by
    unfold m
    rw [Cut.total_mass β a w B continuous_const]
    simp only [one_mul]
    rfl
  have he : |∑ D ∈ B.powerset, (f D - c * m D)| ≤
      ∑ D ∈ B.powerset, (ε * m D + C * (k D * m D)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D hD =>
      local_error hβ hF hf hc hε (hg D (Finset.mem_powerset.mp hD)))
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hu,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,hu] at he
  unfold f at he
  rw [Cut.total_mass β a w B hF] at he
  rw [mean,div_sub' hz.ne',mul_comm _ c,abs_div,abs_of_pos hz,div_le_iff₀ hz,add_mul,mul_assoc C]
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (hc.1.trans hc.2)))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Limit
end
