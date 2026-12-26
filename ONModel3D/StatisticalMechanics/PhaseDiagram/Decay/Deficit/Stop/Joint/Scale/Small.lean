module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Scale.Power

/-! Absolute margins between the low tests, the scalar test and the common improvement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance

open MeasureTheory Finset Ladder Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open Joint (Mark Layout)

variable {A C p δ : ℝ} {L : ℕ}

open Filter
open Joint (radius pairRadius reserve thickness startGain)
open Joint.Control (shrink initialCost)
variable {κ b c : ℝ} {n H : ℕ}

theorem cubic_margin (hκ : 0 < κ) (δ b C M : ℝ) (H : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := atScale κ b δ n H
      320*C*r.y*r.u ≤ r.k ∧ 10*M*r.k ≤ r.ε*r.u := by
  have h₁ : -(κ/1000) + -(3*(δ/100)/2) < -index κ δ := by unfold index; linarith
  have h₂ : -index κ δ < -(κ/10000) + -(3*(δ/100)/2) := by unfold index; linarith
  filter_upwards [eventually_ge_atTop 1,power_le (320*C) h₁,power_le (10*M) h₂] with n hn hc hm
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  dsimp only [atScale,Joint.radius,Joint.Control.shrink]
  rw [mul_assoc (320*C),← Real.rpow_add hn',← Real.rpow_add hn']
  exact ⟨hc,hm⟩

theorem margins (hκ : 0 < κ) (hκ' : κ ≤ δ/10^6) (hδ' : δ ≤ 1/10^5)
    (b : ℝ) (H : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := atScale κ b δ n H
      80*r.u ≤ r.t ∧ r.t ≤ r.a/2 ∧ 6*r.k ≤ r.u ∧ 1000*r.k ≤ r.y ∧
      r.x ≤ r.k*r.ω ∧ r.x ≤ 1/10000 := by
  have h₁ : -(3*(δ/100)/2) < -(5*(δ/100)/4) := by linarith
  have h₂ : -(5*(δ/100)/4) < -(δ/100) := by linarith
  have h₃ : -index κ δ < -(3*(δ/100)/2) := by unfold index; linarith
  have h₄ : -index κ δ < -(κ/1000) := by unfold index; linarith
  have h₅ : -((H:ℝ)+1) < 0 := by linarith [H.cast_nonneg (α := ℝ)]
  filter_upwards [eventually_ge_atTop 1,power_le 80 h₁,power_le 2 h₂,
    power_le 6 h₃,power_le 1000 h₄,power_le 10000 h₅] with n hn ha hb hc hd he
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [Real.rpow_zero] at he
  refine ⟨ha,by dsimp only [atScale]; linarith,hc,hd,?_,by dsimp only [atScale]; linarith⟩
  dsimp only [atScale]
  rw [← Real.rpow_add hn']
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by unfold index; linarith)

theorem slope (F : Factor A C p) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, strength * radius κ n ^ 2 ≤ F.strength ∧
      2 * strength * radius κ n ^ 2 ≤ F.response ∧
      F.stable * strength * radius κ n ^ 2 ≤ 1 := by
  have ht : Tendsto (radius κ) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < κ/1000)).comp tendsto_natCast_atTop_atTop
  have h (D : ℝ) : Tendsto (fun n => D * radius κ n ^ 2) atTop (nhds 0) := by
    simpa using (ht.pow 2).const_mul D
  exact ((h _).eventually_le_const F.peak.positive).and
    (((h _).eventually_le_const F.column.error).and ((h _).eventually_le_const zero_lt_one))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
