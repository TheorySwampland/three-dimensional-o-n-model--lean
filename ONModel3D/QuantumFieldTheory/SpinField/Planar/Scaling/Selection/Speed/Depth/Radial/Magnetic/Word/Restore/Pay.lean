module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Calibrated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed half-unit of the cubic exponential absorbs the factor of two in the covariance comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Reference MeasureTheory Filter Finset
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index referenceMass shell thickness)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Contact (marks stationaryPoint)
open Meet.Weight (start)
open Meet.Marker (word rest Second)
open Meet.Calibration (normalized)
open scoped Classical Topology
open Meet.Mixing (mean)

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype κ] [DecidableEq κ]
    {m g j : ℕ} {K : Channel (width m) (A × Tag.Bits)}
    {μ : FieldLaw 2} {W : Reader (A × Tag.Bits)} {k : Critical.Interaction.Kernel 2}
    {δ ε B C L c ρ d : ℝ} {F : Frame κ} {b : Book κ}

def Paid (j : ℕ) (ρ c : ℝ) : Prop :=
  128 ≤ thickness 4 j ∧ 1 ≤ (j:ℝ) ∧ 2*ρ+c+1 ≤ (1/2:ℝ)*j

theorem paid (ρ c : ℝ) : ∀ᶠ j in atTop, Paid j ρ c := by
  filter_upwards [eventually_ge_atTop 128,
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually_ge_atTop
      (2*(2*ρ+c+1))] with j hj h
  have hj' : 1 ≤ j := by omega
  refine ⟨?_,by exact_mod_cast hj',by linarith only [h]⟩
  rw [thickness,max_eq_right hj']
  exact hj.trans (Nat.le_self_pow (by decide) _)

theorem Paid.rate (h : Paid j ρ c) :
    2*Real.exp (-2*(j:ℝ)^3) ≤ Real.exp (-2*(1/2)*(j:ℝ)^3) := by
  have h₁ := one_le_pow₀ h.2.1 (n := 3)
  have he : 2 ≤ Real.exp ((j:ℝ)^3) :=
    (by linarith only [h₁] : (2:ℝ) ≤ (j:ℝ)^3 + 1).trans (Real.add_one_le_exp _)
  exact (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
