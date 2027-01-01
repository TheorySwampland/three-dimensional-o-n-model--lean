module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Charts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On each auxiliary disk absorb the logarithmic diameter cost in the initial test. Undo this real normalization at the final readout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z Z' : Tilt A} {T : ℕ → Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

open Reflect.Readout (Reads)
open UniqueCFT.Observation
variable {V L : Finset Site} {F : Test A}

variable {D : Finset (Finset Site)}

variable {n j p ℓ : ℕ} {ω : ℕ → Finset Site → ℂ} {s c : ℝ}

variable {a : ℕ} {ρ d : ℝ} {U : ℕ → Finset Site}

def price (B ρ : ℝ) (a : ℕ) := exp (B*ρ*(a+1:ℝ))

def scaled (B ρ : ℝ) (a : ℕ) (F : Test A) : Test A := fun w => (price B ρ a)⁻¹ * F w

omit [MeasurableSpace A] [Fintype A] [Nonempty A] in
theorem scaled_reads (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (a : ℕ) (hf : Reads M F) :
    Reads M (scaled B ρ a F) := by
  have hp := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ B*ρ*(a+1:ℝ))
  refine ⟨fun x y h => by rw [scaled,scaled,hf.support h],
    fun w => mul_nonneg (by unfold price; positivity) (hf.pos w),fun w => ?_⟩
  exact (mul_le_of_le_one_left (hf.pos w) (inv_le_one_of_one_le₀ hp)).trans (hf.unit w)

omit [Fintype A] [Nonempty A] in
theorem scaled_mean (Z : Tilt A) (F : Test A) (B ρ : ℝ) (a : ℕ) (z : ℂ) :
    Z.mean ∅ (scaled B ρ a F) z = ((price B ρ a:ℂ))⁻¹ * Z.mean ∅ F z := by
  simp only [Tilt.mean,scan,scaled,Complex.ofReal_mul,Complex.ofReal_inv,mul_assoc]
  rw [MeasureTheory.integral_const_mul]

omit [Fintype A] [Nonempty A] in
theorem recover_mean (Z : Tilt A) (F : Test A) (B ρ : ℝ) (a : ℕ) :
    Z.mean ∅ F = fun z => (price B ρ a:ℂ) * Z.mean ∅ (scaled B ρ a F) z := by
  have hp : (price B ρ a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  exact funext fun z => by rw [scaled_mean,mul_inv_cancel_left₀ hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
