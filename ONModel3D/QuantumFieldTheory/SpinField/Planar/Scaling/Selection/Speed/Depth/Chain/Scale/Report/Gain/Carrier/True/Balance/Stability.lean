module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Refill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Posterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform first moment stability for every fine mask and every
intermediate exterior. The inner and outer radii can differ by a fixed factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo mix mix_in mix_out)
open Meet.Reading (project)
open Real (log exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {F C : Type} [Fintype F] [Fintype C] {L : ℕ} {P : Sensor F 0 L} {K : F → Law C}
    {ν : ProbabilityMeasure Ω} {S W V U : Finset Site}

variable {I : Finset Site} [Nonempty F] [Nonempty C] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace C] [MeasurableSingletonClass C]

open NonGaussian
open Critical.Cut (box_subset)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Meet.Taylor (loss)

def Stable (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (K : F → Law C) (d D : ℝ) :=
  ∀ {m n N : ℕ} {U : Finset Site}, 2*m ≤ n → 4 ≤ n → n ≤ N → box n ⊆ U → U ⊆ box N →
    ∀ S : Finset Site, (field ν (duo P K) (box N)).mean (fun x =>
      |part (page K (box N) (field ν P (box N)) x) U (box m) S -
        part (page K (box N) (field ν P (box N)) x) (box n) (box m) S|) ≤ D*exp (-(d*n))

theorem loss_small {m n : ℕ} (hm : 2*m ≤ n) (κ : ℝ) :
    loss κ (box m) ≤ (2+|log κ|)*(1+(n:ℝ))^3 := by
  have h₁ : 1 ≤ (1+(n:ℝ))^3 := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h₂ : ((box m).card:ℝ) ≤ (1+(n:ℝ))^3 := by
    rw [box_card]
    exact_mod_cast Nat.pow_le_pow_left (show 2*m+1 ≤ 1+n by omega) 3
  rw [loss,add_mul,mul_comm |log κ|]
  exact add_le_add (le_mul_of_one_le_right zero_le_two h₁)
    (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))

theorem stability (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → ∃ d > (0:ℝ), ∃ D > (0:ℝ),
    ∀ {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C]
      [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace C] [MeasurableSingletonClass C]
      {L : ℕ} {P : Sensor F 0 L} {K : F → Law C} {δ : ℝ}, δ ≤ δ₀ → Regular P K κ δ →
      Stable ν P K d D := by
  obtain ⟨δ₀,A,c,hδ₀,hA,hc,hd⟩ := physical_discrepancy hν Current.bounded_twist
  obtain ⟨B,hB,hpow⟩ := power_decay 5 (half_pos hc)
  refine ⟨δ₀,hδ₀,fun κ hκ => ⟨c/2/2,by positivity,(2+|log (κ^2)|)*A*B,by positivity,?_⟩⟩
  intro F C _ _ _ _ _ _ _ _ L P K δ hδ h m n N U hmn hn hN hu hv S
  let Q := mix P (coarse P K) S
  have hp : ∀ j (y : Word (F × C) j), Q.mass ν y = entries (mixedLaw ν P K S) (box j) y :=
    fun _ y => field_entries ν Q y
  have hm : m ≤ n := by omega
  have ht := hd Q hp hm hN (fun i hi => (h.masks S n hn i hi).trans hδ)
  have he : exp (-(c*((n:ℝ)-m))) ≤ exp (-(c/2*n)) := by
    have hu : 2*(m:ℝ) ≤ n := by exact_mod_cast hmn
    exact Real.exp_le_exp.mpr (by nlinarith only [hu,hc])
  refine (part_bound h hκ ν (box_subset hm) hu hv S).trans ?_
  refine (mul_le_mul_of_nonneg_left ht (Meet.Taylor.loss_nonneg ..)).trans ?_
  calc
    _ ≤ (2+|log (κ^2)|)*(1+(n:ℝ))^3 * (A*(1+(n:ℝ))^2*exp (-(c/2*n))) :=
      mul_le_mul (loss_small hmn _) (mul_le_mul_of_nonneg_left he (by positivity))
        (by positivity) (by positivity)
    _ = (2+|log (κ^2)|)*A*((1+(n:ℝ))^5*exp (-(c/2*n))) := by ring
    _ ≤ (2+|log (κ^2)|)*A*(B*exp (-(c/2/2*n))) :=
      mul_le_mul_of_nonneg_left (hpow n (Nat.cast_nonneg _)) (by positivity)
    _ = _ := (mul_assoc ..).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
