module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.History.Expense
import Mathlib.Tactic.Linarith

/-! Reserve the degree price after the funding floor is known and before choosing the pair of common tariffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Filter Shield.Frontier.Letter.Physical.TreeLaw.Stop
open Letter.Period.Magnetic.Report (zone)
open Seed.Cap.Occupied.History.Cloud (tax shell)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (log exp)

theorem recorded_fees (m : ℕ) (H v μ gap S κ : ℝ) :
    ∃ K : ℝ, 128 ≤ K ∧ 32*H+32 ≤ K ∧ 64*(width m:ℝ) ≤ K ∧
    ∃ b ≥ (0:ℝ), S ≤ exp b ∧ κ⁻¹ ≤ exp b ∧
    ∃ d ≥ (0:ℝ), 1 + tax K ≤ d ∧ μ*gap*tax K ≤ d ∧ μ*gap*shell 32 ≤ d ∧ μ*gap*shell (16*H) ≤ d ∧
    ∃ g : ℝ, d*(3+2*Join.allowance H (zone m v)) ≤ g ∧
    ∀ᶠ k : ℕ in Filter.atTop, b*Join.allowance H (zone m v)+g ≤ (k:ℝ) ∧
      16*log (width m) ≤ (k:ℝ) := by
  let K := max 128 (max (32*H+32) (64*(width m:ℝ)))
  let b := max 0 (max S κ⁻¹)
  have he : max S κ⁻¹ ≤ exp b :=
    (le_max_right 0 _).trans (by change b ≤ exp b; linarith only [Real.add_one_le_exp b])
  let d := max (max 0 (1+tax K)) (max (μ*gap*tax K) (max (μ*gap*shell 32) (μ*gap*shell (16*H))))
  let g := d*(3+2*Join.allowance H (zone m v))
  refine ⟨K,le_max_left ..,(le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..),b,le_max_left ..,
    (le_max_left ..).trans he,(le_max_right ..).trans he,d,
    (le_max_left ..).trans (le_max_left ..),(le_max_right ..).trans (le_max_left ..),
    (le_max_left ..).trans (le_max_right ..),
    ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..),
    ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..),g,le_rfl,?_⟩
  exact tendsto_natCast_atTop_atTop.eventually
    ((Filter.eventually_ge_atTop _).and (Filter.eventually_ge_atTop _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
