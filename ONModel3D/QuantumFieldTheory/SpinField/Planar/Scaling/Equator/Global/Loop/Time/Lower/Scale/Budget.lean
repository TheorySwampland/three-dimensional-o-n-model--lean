module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Schedule
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A direct rectangular price pays the normalized plate in every direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G}

open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse
open PulseWord.Algebra Pressure.Budget
open scoped ENNReal

namespace WindowData

variable [TopologicalSpace.SeparableSpace H] {D : CutData K.system} {Z ρ : ℝ}
    (p : WindowData D) (v : Vacuum G.vacuum)

def plate (hZ : 0 ≤ Z) (hb : ProbePrice G Z) (hρ : 0 < ρ) : Pressure.Budget.Plate G ρ (Pressure.Budget.weight * Z) where
  radius := W ρ/256
  positive := div_pos (W_pos hρ) (by norm_num)
  d := finite_budget K v p.planar p.horizontal p.cost (W_pos hρ)
  price := by
    have hw := W_pos hρ
    have h := (price_to_probe K v p.planar p.horizontal hw (hat_direction hw _)
      (hat_support _) (hat_size hw)).trans (hb _ hw)
    have hfee := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hZ)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfee zero_le_two)
      (show 0 ≤ (W ρ/256)*(W ρ/1024) by positivity)).trans_eq ?_
    rw [Pressure.Budget.weight,W_mul ρ]
    ring

include p in
theorem fixed_quote (d : RailSchedule G.net G.vacuum 1) (hZ : 0 ≤ Z) (hb : ProbePrice G Z) :
    Quote d v (fun _ => Pressure.Budget.weight * Z) := by
  have hh := mul_nonneg Pressure.Budget.weight_pos.le hZ
  refine quote p.toPlatformData d v hh ?_
  intro ρ s hρ _
  apply (p.plate v hZ hb hρ).rate D v hh d.tests
  exact fun F => Comparison.compares (p.comparison v _) _ rfl rfl rfl F

end WindowData

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
