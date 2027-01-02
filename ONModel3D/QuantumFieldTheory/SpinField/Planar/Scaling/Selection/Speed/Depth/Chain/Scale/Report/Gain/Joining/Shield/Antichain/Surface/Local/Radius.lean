module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Local.Area
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convert the quadratic observation radius to one logarithmic charge per attaching object. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch

open Network.Volume (unitVolume unitVolume_pos unitVolume_eq)
open Seed.Cap.Occupied.History (Cloud)
open Seed.Cap.Occupied.History.Cloud (tax tax_nonneg)
open Real (log exp)
open scoped Classical
set_option maxHeartbeats 1000000

open Finset
variable {K H α u b v t : ℝ} {i j m : ℕ}
local notation "W" => (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)

def reachPrice (K : ℝ) (i : ℕ) := K*(1+(i:ℝ))^2

theorem reach_lower (hK : 1 ≤ K) (i : ℕ) : K ≤ reachPrice K i :=
  le_mul_of_one_le_right (zero_le_one.trans hK)
    (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))

theorem reach_scale (hK : 32 ≤ K) (i : ℕ) :
    32 * (↑((1+i)^2:ℕ):ℝ) ≤ reachPrice K i := by
  unfold reachPrice
  push_cast
  exact mul_le_mul_of_nonneg_right hK (sq_nonneg _)

theorem reach_tax (hK : 1 ≤ K) (hi : i ≤ j) :
    tax (reachPrice K i) ≤ tax K + 2*unitCharge*j := by
  have hp : 0 < 1+(i:ℝ) := add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _)
  have h₀ : log (1+(i:ℝ)) ≤ j := by
    linarith only [Real.log_le_sub_one_of_pos hp,(Nat.cast_le.mpr hi : (i:ℝ) ≤ j)]
  change unitCharge*(log (K*(1+(i:ℝ))^2)+3) ≤ unitCharge*(log K+3) + _
  rw [Real.log_mul (zero_lt_one.trans_le hK).ne' (pow_pos hp _).ne',Real.log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h₀ unitCharge_pos.le]

def running (K B L : ℝ) := 3*B*tax K + 2*unitCharge*L

theorem running_step (hK : 1 ≤ K) (hi : i ≤ j) {a s : ℕ} (hs : a ≤ s) (B L : ℝ) :
    running K B L + (a * tax (reachPrice K i) + 2 * (s:ℝ) * tax K) ≤
      running K (B+s) (L+(j:ℝ)*a) := by
  have hh := mul_le_mul_of_nonneg_left (reach_tax hK hi) (Nat.cast_nonneg (α:=ℝ) a)
  have he := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hs : (a:ℝ) ≤ s)) (tax_nonneg hK)
  unfold running
  linarith only [hh,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
