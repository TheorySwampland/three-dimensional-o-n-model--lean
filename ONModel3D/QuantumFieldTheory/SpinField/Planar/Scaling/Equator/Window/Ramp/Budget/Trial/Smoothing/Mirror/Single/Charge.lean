module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Gather
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a fixed record the mean of the absolute readings is charged
before summing the descriptions of the signs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Single

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open WallGate
open Record

variable {Ω : Finset Site} {o : ↥Ω} {s : Side} {F : Angles Ω → ℝ}


theorem value_one (o : ↥Ω) (s : Side) (ω : BondState s.area) (a : Angles Ω) :
    Record.value o s (fun _ => 1) ω a =
      Cluster.inner o ω a * Record.mass o s ω a / (copies Ω * Record.total o) := by
  simp only [Record.value,Pattern.single,Record.reading,Cluster.read_one,one_mul,Record.mass,Pin.mass]

theorem sum_price {ι : Type} [Fintype ι] (o : ↥Ω) (s : Side)
    (H : ι → Angles Ω → ℝ) (hh : ∀ z, ∑ i, |H i z| ≤ 2)
    (ω : BondState s.area) (a : Angles Ω) :
    (∑ i, price o s (H i) ω a) ≤
      8 * (4 ^ Tail.count s.window s.wall ω * Record.value o s (fun _ => 1) ω a) := by
  have hm : 0 < Record.mass o s ω a := Pin.mass_pos ..
  have hc := copies_pos Ω
  have ht := total_positive o
  have hn := Cluster.inner_nonneg o ω a
  have hu : (∑ i, Pattern.mean (Record.reading o s (H i) ω a)) ≤ 2 :=
    Pattern.sum_mean_le _ (Cluster.sum_read o s.window s.wall ω H hh a)
  rw [value_one]
  simp only [price, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
  refine le_trans ?_ (le_of_eq (show
    Cluster.inner o ω a * (4 ^ (Tail.count s.window s.wall ω + 1) * 2 * Record.mass o s ω a) /
      (copies Ω * Record.total o) = _ by rw [pow_succ]; ring))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) hm.le) hn)
    (mul_pos hc ht).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Single
