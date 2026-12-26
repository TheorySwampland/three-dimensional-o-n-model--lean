module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Assembly.Interior

/-! Moment and scale selection for the three simultaneous lists of stopping tests. -/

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

theorem order (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ p : ℝ, 128 ≤ p ∧ 100 ≤ p*δ ∧ 20 ≤ p*κ/10^5 ∧ Joint.Control.Board.Fitted p ∧
      ∃ r : ℕ, 1 ≤ r ∧ p = 4*r := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max 128 (max (100/δ) ((20*10^5)/κ)))
  have h₁ : 128 < (r:ℝ) := lt_of_le_of_lt (le_max_left _ _) hr
  have h₂ : 100 < (r:ℝ)*δ :=
    (div_lt_iff₀ hδ).mp (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hr)
  have h₃ : 20*10^5 < (r:ℝ)*κ :=
    (div_lt_iff₀ hκ).mp (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hr)
  have hr' : 1 ≤ r := by exact_mod_cast (show 1 ≤ (r:ℝ) by linarith)
  exact ⟨8*r,by linarith,by linarith,by linarith,Joint.Control.Board.fitted hr',
    2*r,by omega,by push_cast; ring⟩

theorem stages (hκ : 0 < κ) (hκ' : κ ≤ δ/10^6)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10^5) (hc : δ ≤ c) (hb : 0 < b)
    (hA : 1 ≤ A) (hr : 10^11 ≤ A*δ) (d D U : ℝ) (h : ℕ) :
    ∃ (C p : ℝ) (F : Factor A C p) (a Z : ℝ), ∀ᶠ n : ℕ in atTop,
      Stage F κ b c δ d D a Z n h ∧ Joint.Live.Ready δ κ p h U n := by
  obtain ⟨p,hp,hp₁,hp₂,hp₃,hp₄⟩ := order hκ hδ
  obtain ⟨a,ha,C,hC,hm⟩ := Joint.Control.prepared
  have hp' : 2 ≤ p := by linarith
  have hC' : 1 ≤ C := by linarith
  have hδp : 4 ≤ δ*p := by linarith
  obtain ⟨F⟩ := factor hA hC' hp'
  obtain ⟨Z,hZ,ht⟩ := paired hA hC' hκ hκ' hb hp₁ h
  have hm' := hm hκ (by linarith) (by linarith : κ ≤ c) hA hp' hp₃ (by linarith)
    hp₂ hδ (by linarith) (by norm_num : (0:ℝ) < 1/10^10) (by norm_num) hZ d D 1
  refine ⟨C,p,F,a,Z,?_⟩
  filter_upwards [eventually_ge_atTop 240,(Joint.first_large hκ).eventually_ge_atTop 10,
    (Joint.first_large hκ).eventually_ge_atTop ⌈(2:ℝ)^(A+1)⌉₊,
    fits F hC' hκ hκ' hδ' hb h,opening hκ hκ' hc,cheap hκ A d D δ b h,Joint.Last.room hκ ha,
    hm',ht,Joint.Live.eventually_ready hδ hδ' hκ hκ' hp hδp hp₂ hp₄ h U] with n hn
      h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  exact ⟨⟨hn,hκ,hA,hp',hδ,hδ',hr,hδp,hp₂,h₁,(Nat.le_ceil _).trans (Nat.cast_le.mpr h₂),
    h₃,h₄,h₅,ha,h₆,h₇,h₈⟩,h₉⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
