module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! One lower bound on the logarithmic radius handles the true tails,
all annuli and the chosen loss in the primitive estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter Reference
open Real (exp log)
open scoped Classical Topology

variable {P : Precision} {s N n I k m a : ℕ} {x y e R d D c C T : ℝ}

open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (loss)

variable {κ M L : ℝ}

variable {B t j : ℕ}

open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
variable {b w : ℝ} {u : ℕ}

theorem jetBudget_eventually (B t : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ hx : 256 ≤ x, JetBudget (jetPrecision B t hx) (t+1) := by
  have he : ∀ᶠ x : ℝ in atTop, ∀ i ∈ range (t+2), ∀ hx : 256 ≤ x,
      Fibre.Budget (jetPrecision B t hx) i := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    filter_upwards [eventual_constant (2*Fibre.cost i),eventual_constant (2*Fibre.loss i),
      eventual_constant (Fibre.loss i*4^i),eventual_constant ((2:ℝ)^(i+1))]
      with x h₁ h₂ h₃ h₄
    exact fun _ => ⟨h₁,h₂,h₃,h₄⟩
  filter_upwards [he,eventual_constant ((t+1+1:ℕ):ℝ)] with x hx hl
  exact fun h => ⟨fun i hi => hx i (mem_range.mpr (by omega)) h,hl⟩

def jetLength (t : ℕ) := 64*8^(t+1)

theorem jetLength_pos (t : ℕ) : 0 < jetLength t := by unfold jetLength; positivity

theorem jetLength_fits (t N : ℕ) :
    64*Ring.radius (N/jetLength t) (t+1) ≤ N := by
  rw [Ring.radius,← mul_assoc]
  exact Nat.mul_div_le _ _

theorem jetLength_lower (hB : 1 ≤ B) (hx : 256 ≤ x) (hR : 1 ≤ R)
    (hN : (jetLength t:ℝ)*(R+1)*(1-log (jetScale B x)) ≤ N) :
    R*x ≤ ((N/jetLength t:ℕ):ℝ) := by
  rw [jetScale,Real.log_exp] at hN
  have hp := jetLength_pos t
  have hj : 0 < (jetLength t:ℝ) := by exact_mod_cast hp
  have hb : 1 ≤ (B:ℝ) := by exact_mod_cast hB
  have hu : 0 ≤ x := by linarith only [hx]
  have hz : R*x+1 ≤ (R+1)*(1 - -(4*B*x)) := by
    have h₁ := le_mul_of_one_le_left hu (show 1 ≤ 4*(B:ℝ) by linarith only [hb])
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ R+1 by linarith only [hR])
    linarith only [h₂,hx,hR]
  have ht : (N:ℝ) < (jetLength t:ℝ)*(((N/jetLength t:ℕ):ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ N hp
  have hl := mul_le_mul_of_nonneg_left hz hj.le
  exact le_of_lt (by linarith only [((mul_lt_mul_iff_right₀ hj).mp
    (show (jetLength t:ℝ)*(R*x+1) < jetLength t*(((N/jetLength t:ℕ):ℝ)+1)
      from lt_of_le_of_lt (hl.trans (by rw [← mul_assoc]; exact hN)) ht))])

structure JetRadius (B t j I k u : ℕ) (R d e b c : ℝ) : Prop where
  one : 1 ≤ R
  sufficient : (jetReserve B t:ℝ)*I ≤ d*R
  energy : (jetReserve B t:ℝ) ≤ e*R
  primitive : (jetReserve B t:ℝ)+4*B*u ≤ b*R
  observed : (jetReserve B t:ℝ)*k+1 ≤ c*R
  screen : (jetReserve B t:ℝ)*j ≤ d*R

theorem jetRadius_exists (B t j I k u : ℕ) (hd : 0 < d) (he : 0 < e)
    (hb : 0 < b) (hc : 0 < c) : ∃ R, JetRadius B t j I k u R d e b c := by
  have hu (z : ℝ) (hz : 0 < z) (B : ℝ) : ∀ᶠ R : ℝ in atTop, B ≤ z*R := by
    filter_upwards [eventually_ge_atTop (B/z)] with R h
    exact (div_le_iff₀' hz).mp h
  have hh : ∀ᶠ R : ℝ in atTop, JetRadius B t j I k u R d e b c := by
    filter_upwards [eventually_ge_atTop (1:ℝ),hu d hd ((jetReserve B t:ℝ)*I),
      hu e he (jetReserve B t),hu b hb ((jetReserve B t:ℝ)+4*B*u),
      hu c hc ((jetReserve B t:ℝ)*k+1),hu d hd ((jetReserve B t:ℝ)*j)]
      with R h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  exact hh.exists

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
