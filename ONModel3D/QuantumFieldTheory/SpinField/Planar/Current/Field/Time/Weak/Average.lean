module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Scaled
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Put the dyadic moment test on a translated periodic chart. The
graph is tested at the original radii, and the field cap is divided
by the square root of the positive terminal radius exactly once. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Susceptibility.Average (Rotor)
open NonGaussian (betaChi)
open NonGaussian.Relative.Weak (State)
open NonGaussian.Bridge.Prediction (mem_region region_mono)
open Scaling.Thermal.Length
open Scaling.Thermal.Length.Weak (level)
open Twist.Row
open Twist.Row.Jump (tile mem_tile)

variable {ρ F : ℝ}

theorem BlockAverage.average (ha : BlockAverage ρ) (hF : 1 ≤ F) : AverageAt ρ F := by
  obtain ⟨ε,C,hε,hC,h⟩ := ha
  obtain ⟨M,hM,hi⟩ := Retain.Periodic.interior
  have hF' := zero_lt_one.trans_le hF
  refine ⟨ε,343*C*F,hε,by positivity,3*M,by omega,?_⟩
  intro j t hreg
  obtain ⟨δ,hδ,hblock⟩ := h j
  have hD := Volume.duration_le (j := j) hreg
  have hm : M*(3*t) = 3*M*t := by ring
  have ht : 3*t ≤ 3*M*t := by
    rw [← hm]
    exact Nat.le_mul_of_pos_left _ (by omega)
  filter_upwards [hi M le_rfl (3*t) hδ,
    Susceptibility.Kernel.tendsto_side.eventually (eventually_gt_atTop (2*(3*M*t)))]
    with P hI hp o z S q h₀ hh u hu hu' f hf hq _ hf' W Q p hcap
  let R : Rotor _ _ := { rotor P hh with
    f := Scaling.Thermal.Ring.Patch.field S h₀
    field := fun _ => ite_nonneg hh le_rfl }
  have hsub : tile t z ⊆ NonGaussian.Bridge.Prediction.region z (3*t) :=
    fun i hi => mem_region.mpr (mem_tile.mp hi)
  have hfull (i) (hi : i ∈ tile t z) : q (p i) = 1 :=
    intact hp hq i (region_mono z ht (hsub hi))
  have hstate : Retain.Weak.Interior (XY.freeState betaChi)
      (State.ofGraph (Mark.scaled R q u).base 1 p) (tile t z) δ := by
    rw [Mark.scaled_state]
    exact (hI o z q hq.1 hq.2.1 (fun i hi => intact hp hq i (by rwa [← hm]))).restrict hsub
  have hs := Real.sqrt_pos.mpr hu
  have hrow := hblock (Mark.scaled R q u) p (tile t z) (f / Real.sqrt u)
    (div_pos hf hs) ((div_le_iff₀ hs).mpr hf') hstate (scaled_cap R p hq.1 hu hfull hcap)
  refine (scaled_sum R p hq.1 hq.2.1 hu hu' hfull hrow).trans ?_
  refine (mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq ?_
  unfold Volume.unit
  change 343*C*f*((tile t z).card:ℝ)*(F*((t:ℝ)^3 * _)) = _
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
