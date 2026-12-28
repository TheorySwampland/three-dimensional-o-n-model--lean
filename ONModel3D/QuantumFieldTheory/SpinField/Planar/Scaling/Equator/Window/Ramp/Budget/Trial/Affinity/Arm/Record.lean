module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Record.Vertical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Reversal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Switch
import Mathlib.Tactic.FinCases

/-! Select a color and a common reflection of the test support for each good table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm

open StatisticalMechanics PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Arm (BondState connected kernel kernel_nonneg continuous_kernel kernel_support)
open NonGaussian (betaChi)

open Stress.Fixed.Gap.Arm.Uncolored
open Thermal.Exclusion.Delete.Single (Grouping grouping mem_contacts)
open XY.Current (internalBonds mem_internal)

variable {Λ A U I : Finset Site} {u : BondState A} {q : Site → Site} {z : Site}

theorem record (ha : A ⊆ Λ) (_hu : U ⊆ A) (hi : I ⊆ A) (hne : I.Nonempty)
    (u : BondState A) (h : ¬ Bad U I u) :
    ∃ (w : Circle) (q : ↥Λ → ↥Λ) (i : ↥Λ),
      i ∈ region Λ A ∧ (∀ j ∈ region Λ U, q j = i) ∧
      IsRecord (region Λ A) (region Λ I) (Angle.start Λ) (Angle.stop Λ)
        (fun _ => betaChi) q (fun a => sample Λ (kernel u) (Affinity.spin w a)) := by
  by_cases hv : Double U I u 1
  · have hh : ¬ Double U I u 0 := by
      intro hh
      exact h (fun i => by fin_cases i <;> assumption)
    have h' : ¬ Double U I (swap u) 1 := by
      simpa only [Double, Stress.Fixed.Gap.Arm.connected, swap_vertical] using hh
    obtain ⟨q, i, hi', hq, hr⟩ := Group.vertical_record ha hi hne (swap u) h'
    refine ⟨quarter, q, i, hi', hq, ?_⟩
    have he : (fun a => sample Λ (kernel u) (Affinity.spin quarter a)) =
        sample Λ (kernel (swap u)) := by
      funext a
      have ht : Affinity.spin quarter a = turn a⁻¹ := by
        funext j
        simp [Affinity.spin, turn, div_eq_mul_inv]
      rw [ht, kernel_turn i ha, kernel_inverse i ha]
    rw [he]
    exact hr
  obtain ⟨q, i, hi', hq, hr⟩ := Group.vertical_record ha hi hne u hv
  have hid (a : ↥Λ → Circle) : Affinity.spin 1 a = a := by
    funext j
    exact one_mul _
  exact ⟨1, q, i, hi', hq, by simpa only [hid] using hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
