module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare.Segment
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Result

/-! Insert the same wall in both boxes and then remove it separately
from the two laws. The reference graph has no external signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare

open Filter ExternalField
open LeeYang (mean bias)

variable {N : ℕ+} {β h : ℝ} {a j : Fin N} {S Λ : Finset Site} {b w : Profile N}

theorem compare (hβ : 0 < β) (haj : a ≠ j) (hp : Transfer.Pairs β a j h)
    (hs : ∀ x ∉ S, b x = 0) (ha : ∀ x, b x a = 0) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 2*n ≤ r → r ≤ n^8 →
    ∀ (K : Type) [Fintype K] (w : Profile N) (J : K → ↥(box r) → ℝ),
      Wire.Data β a j h r w J →
      |mean (Wire.action β a (box r) w J) (fun σ => Real.exp (source (box r) b 0 σ)) -
        mean (ExternalField.action β (box r) (axial j h) 0)
          (fun σ => Real.exp (source (box r) b 0 σ))| ≤
        2 * Real.exp (weight S b) * (weight S b + 1) / (n:ℝ) := by
  filter_upwards [wall_change hβ.le haj hp hs ha,
    Clamp.abs_sub hβ j h _ (Real.exp_pos (weight S b))]
    with n hn hc r hr hr' K inst w J hw
  let F (σ : Pattern N (box r)) := Real.exp (source (box r) b 0 σ)
  have hF : Continuous F := (Mixed.continuous_source _ _ _).rexp
  have hB (σ) : F σ ∈ Set.Icc 0 (Real.exp (weight S b)) :=
    ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (le_of_abs_le (source_bound hs σ))⟩
  have h₀ := free hβ.le haj h r
  have h₁ := hn r hr hr' _ _ _ hw
  have h₂ := hc r (by omega) hr' _ _ a a _ _ _ _ hw.clamp h₀.clamp F hF hB
  have h₃ := hn r hr hr' _ _ _ h₀
  rw [abs_sub_comm] at h₁
  rw [← free_action β a j h r]
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁
    ((abs_sub_le _ _ _).trans (add_le_add h₂ h₃))).trans_eq ?_)
  ring

theorem of_pairs (hβ : 0 < β) (haj : a ≠ j) (hp : Transfer.Pairs β a j h) :
    Match β a j h := by
  intro S b hs ha ε hε
  let C := 2 * Real.exp (weight S b) * (weight S b + 1)
  filter_upwards [compare hβ haj hp hs ha,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C/ε)]
    with n hn hn' hc r hr hr' K inst w J hw
  refine (hn _ hr hr' _ _ _ hw).trans ?_
  rw [div_le_iff₀ (by positivity),mul_comm ε]
  exact (div_le_iff₀ hε).mp hc

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare
end
