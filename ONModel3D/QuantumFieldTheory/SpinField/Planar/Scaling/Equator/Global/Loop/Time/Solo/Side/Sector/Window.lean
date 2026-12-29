module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Sector.Weight
public import UniqueCFT.Selection.PotentialSectorBudget
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Write both physical charges on the common angular interval.
Doubling the shoulder aperture changes the remote and near weights
by reciprocal factors of two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Side

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop UniqueCFT.Selection.WingMotion
open Probe.Straight.Side.Sector (farLog)

variable {S : Finset Sweep.Site → ℝ} {M α β t : ℝ}

theorem far_eq (S : Finset Sweep.Site → ℝ) (hb : 2*β ∈ Ioc (0:ℝ) (1/1000000)) (t : ℝ) :
    farLog S (1/128) (2*β) t = 2 * signal S (far β) t := by
  rw [farLog,signal,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  change UniqueCFT.Selection.farCharge (1/128) (2*β) 1 θ * Inner.fullProfile S (exp t) θ = _
  simp only [farCharge,farCharge.region hb.1 (by norm_num : (0:ℝ) < 1/128) le_rfl,
    show (1:ℝ)/128*(2*β*1) = β/64 by ring,far]
  split <;> ring

theorem near_eq (S : Finset Sweep.Site → ℝ) (hb : 2*β ∈ Ioc (0:ℝ) (1/1000000)) (t : ℝ) :
    smallCharge S (2*β) t = (1/2:ℝ) * signal S (near β) t := by
  let u := fun θ => Sector.growth θ * Inner.fullCharge S (exp t) θ
  have hi : Ioc (0:ℝ) (β/2) ⊆ Ioo 0 (π/2) :=
    fun _ h => ⟨h.1,by linarith only [h.2,hb.2,pi_gt_three]⟩
  rw [smallCharge,show 2*β/4 = β/2 by ring,signal,← integral_const_mul]
  have he : (∫ θ in Ioo (0:ℝ) (π/2), (Ioc (0:ℝ) (β/2)).indicator u θ) =
      ∫ θ in Ioc 0 (β/2), u θ := by
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hi]
  refine he.symm.trans ?_
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  by_cases h : θ ≤ β/2
  · rw [indicator_of_mem (show θ ∈ Ioc 0 (β/2) from ⟨hθ.1,h⟩),near,ite_eq_left h,Inner.fullProfile]
    unfold u Sector.growth
    ring
  rw [indicator_of_notMem (show θ ∉ Ioc 0 (β/2) from fun hu => h hu.2),near,ite_eq_right h,
    zero_mul,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Side
end
