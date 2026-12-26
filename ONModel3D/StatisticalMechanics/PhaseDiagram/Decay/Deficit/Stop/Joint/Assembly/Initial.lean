module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Assembly.Scale
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Zero.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face.Result

/-! The initial low estimate on the kept law with a prescribed power of accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance

open Filter MeasureTheory Finset Ladder Endpoint Report
open Joint (Mark Layout Warm Guard Fence Cover Closed fee reserve thickness radius pairRadius tiny)
open Joint.Control (Setup Prepared SettingAt fixed Many shrink initialCost)
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R J K m n h : ℕ} {A s τ C p δ D κ b c d a Z : ℝ} {I : Type} [Fintype I]
  {P : Protocol ↥(slab s (thickness n) R) K}
  {𝒯 : Test i j ν R (firstOrder κ n) J A P I}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {F : Factor A C p} {E : Setup 𝒯 g m (pairRadius κ n)}
  {f : ℕ → Record K → Prop}

local notation "r₀" => atScale κ b δ n h
local notation "g₁" => One.rate P (unit i j ν R)

theorem eighth (hκ : 0 < κ) (hb : 0 < b) (u : ℝ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-((n:ℝ)^κ)^b/8) ≤ (n:ℝ)^(-u) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (u/(κ*b)) (1/8) (by norm_num)).comp
    (Joint.depth_large hκ hb)
  filter_upwards [eventually_ge_atTop 1,ht.eventually_le_const one_pos] with n hn h₁
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₂ : Joint.depth κ b n ^ (u/(κ*b)) = (n:ℝ)^u := by
    rw [Joint.depth_eq,← Real.rpow_mul hn'.le,mul_div_cancel₀ _ (mul_pos hκ hb).ne']
  rw [Real.rpow_neg hn'.le,← one_div,le_div_iff₀ (by positivity),mul_comm]
  rw [Function.comp_apply,h₂] at h₁
  refine le_trans (le_of_eq ?_) h₁
  unfold Joint.depth
  congr 2
  ring

theorem initial {β : ℝ} (hs : Setting β ν i j) :
    ∃ c > (0:ℝ), ∃ η₀ > (0:ℝ), ∃ κ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ b > (0:ℝ), ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ C₀ : ℝ, ∀ h : ℕ,
    ∀ᶠ n : ℕ in atTop, Late i j ν η C₀ fun R =>
      Joint.Live.Initial i j ν R (thickness n) (tiny κ b n) c ((n:ℝ)^(-((h:ℝ)+1))) := by
  obtain ⟨c,hc,η₀,hη,ha⟩ := Cumulant.Start.cumulant_start hs
  obtain ⟨κ₀,hκ,h₀⟩ := ha (1/2) (by norm_num) (by norm_num)
  refine ⟨c,hc,η₀,hη,κ₀,hκ,?_⟩
  intro κ hk hk' b hb η hη hη' C₀ h
  obtain ⟨n₀,hn⟩ := h₀ κ hk hk' b hb η hη hη' C₀
  filter_upwards [eventually_ge_atTop n₀,eighth hk hb ((h:ℝ)+1)] with n hn' he
  obtain ⟨R₀,hR⟩ := hn n hn'
  refine ⟨R₀,fun R hr hrec g hg hg' hcost => ?_⟩
  intro S Q t u hu hu' r hl hr' l
  exact ((hR R hr hrec g hg hg' hcost t u hu hu').1 r hl hr' l).trans
    (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg ((show 0 ≤ 1/(R:ℝ) by positivity).trans hu) _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
