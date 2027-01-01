module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! A cap of arbitrary radius must use the same absolute period
grid as the ordinary chart. Move the omitted point within the cap
until the diameter of the projected boundary hits a grid scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Spherical
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Set Matrix

local notation "length₀" => QFTInfra.Foundation.radius

variable {κ : Type} (F : Frame κ) {c : Point 2} {r : ℝ}

def projection (F : Frame κ) (c : Point 2) (r : ℝ) : Spacing :=
  ⟨F.period^F.octave (2*r/(4+length₀ c^2)),zpow_pos F.period_pos _⟩

theorem projection_window (hc : length₀ c ≤ 1) (hr : 0 < r) :
    (projection F c r).val*(4+length₀ c^2) ≤ 2*r ∧
    (projection F c r).val ≤ r/2 ∧ r ≤ 3*F.period*(projection F c r).val := by
  have hp : 0 < 4+length₀ c^2 := by positivity
  obtain ⟨hu,hv⟩ := Room.octave_bounds F (by positivity : 0 < 2*r/(4+length₀ c^2))
  have h₁ : (projection F c r).val*(4+length₀ c^2) ≤ 2*r := (le_div_iff₀ hp).mp hu
  have h₂ : 2*r < (projection F c r).val*F.period*(4+length₀ c^2) :=
    (div_lt_iff₀ hp).mp hv
  have he := (projection F c r).property
  have hs := pow_le_pow_left₀ (Mobius.radius_nonneg _) hc 2
  refine ⟨h₁,?_,?_⟩
  · linarith only [h₁,mul_nonneg he.le (sq_nonneg (length₀ c))]
  have ht := mul_pos he F.period_pos
  linarith only [h₂,ht,mul_le_mul_of_nonneg_left hs ht.le]

def ray (t : ℝ) : Point 2 := ![t,0,0]

theorem ray_length {t : ℝ} (ht : 0 ≤ t) : length₀ (ray t) = t := by
  rw [← sq_eq_sq₀ (Mobius.radius_nonneg _) ht,Atlas.radius_sq]
  norm_num [ray]

theorem ray_continuous : Continuous ray := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id
  · exact continuous_const
  exact continuous_const

theorem balance (hc : length₀ c ≤ 1) (hr : 0 < r) :
    ∃ a : Point 2, length₀ (a-c) ≤ r ∧
      (projection F c r).val*r*(4+length₀ a^2) = 2*(r^2-length₀ (a-c)^2) := by
  let a₀ := (projection F c r).val
  let f := fun t => a₀*r*(4+length₀ (c+ray t)^2) + 2*t^2
  have hf : Continuous f :=
    (continuous_const.mul (continuous_const.add
      ((Collision.radius_continuous.comp (continuous_const.add ray_continuous)).pow 2))).add
      (continuous_const.mul (continuous_id.pow 2))
  have hz : ray 0 = 0 := by funext i; fin_cases i <;> rfl
  have hlo : f 0 ≤ 2*r^2 := by
    unfold f a₀
    rw [hz,add_zero]
    linarith only [mul_le_mul_of_nonneg_right (projection_window F hc hr).1 hr.le]
  have hhi : 2*r^2 ≤ f r :=
    le_add_of_nonneg_left (mul_nonneg (mul_pos (projection F c r).property hr).le (by positivity))
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hr.le hf.continuousOn (show 2*r^2 ∈ Icc (f 0) (f r)
    from ⟨hlo,hhi⟩)
  refine ⟨c+ray t,?_,?_⟩
  · rw [add_sub_cancel_left,ray_length ht.1]; exact ht.2
  rw [add_sub_cancel_left,ray_length ht.1]
  unfold f a₀ at he
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end
