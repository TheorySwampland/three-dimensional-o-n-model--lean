module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure.Mode

/-! Strengthen the test relation by all compact magnetic waves. Multiplication by any sine preserves this stronger relation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure

open Filter MeasureTheory Network Critical
open QFTInfra.Foundation (Point)
open Recovery.Strong.Magnetic (Window info record)
open Letter.Period.Magnetic.Initial (wave wave_le)
open scoped Classical Topology

variable {O : Set (Point 2)}

namespace Tests

variable (P : Tests (Field 2))

def waves (O : Set (Point 2)) : Submodule ℝ (Field 2 → ℝ) where
  carrier := {Z | ∀ (f : Window O) (a : ℂ), ‖a‖ ≤ 1 → Z * mode f a ∈ P.space}
  zero_mem' := fun _ _ _ => by rw [zero_mul]; exact P.space.zero_mem
  add_mem' {x y} hx hy f a ha := by
    rw [add_mul]
    exact P.space.add_mem (hx f a ha) (hy f a ha)
  smul_mem' c _ hx f a ha := by
    rw [smul_mul_assoc]
    exact P.space.smul_mem c (hx f a ha)

theorem waves_le (O : Set (Point 2)) : P.waves O ≤ P.space := by
  intro Z hZ
  have hz := hZ (blank O) 1 (norm_one (α := ℂ)).le
  rwa [blank_mode,mul_one] at hz

def shifted (O : Set (Point 2)) : Tests (Field 2) where
  space := P.waves O
  bounded := fun f hf => P.bounded f (P.waves_le O hf)
  stable := by
    intro u Z C hu hb ht f a ha
    refine P.stable (fun n => u n * mode f a) (Z * mode f a) C (fun n => hu n f a ha)
      (fun n x => ?_) (fun x => (ht x).mul_const _)
    rw [Pi.mul_apply,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((wave_le a (x f.val)).trans ha)).trans
      (hb n x)

theorem sine_action (f : Window O) :
    (fun ω : Field 2 => Real.sin (ω f.val)) ∈ (P.shifted O).action := by
  intro Z hz g a ha
  have ha' : ‖-Complex.I * a‖ ≤ 1 := by simpa only [norm_mul,norm_neg,Complex.norm_I,one_mul] using ha
  rw [sine_mode]
  exact P.space.smul_mem _ (P.space.sub_mem (hz _ _ ha') (hz _ _ ha'))

end Tests

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure
end
