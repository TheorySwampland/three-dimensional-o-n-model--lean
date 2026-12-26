module

public import ONModel3D.StatisticalMechanics.Cylinder.Truncation.Pull
public import ONModel3D.StatisticalMechanics.Cylinder.Ratio.Turn
public import ONModel3D.StatisticalMechanics.Cylinder.ZeroMode.Turn

/-! A finite reading contains the transverse zero mode and paired real Fourier coefficients at both layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation

open MeasureTheory Filter Hellinger
open Mehler (Label)
open Restriction (H)
open scoped Topology ComplexConjugate BoundedContinuousFunction

variable {N L : ℕ+} {S : Finset Label} {r R M : ℕ} {ρ β : ℝ}
  {g : H N} {x : Rotor.Field N} {τ : Momentum → ℂ}

/-- One zero mode and two real coordinates in each nonzero Fourier pair, per spin component. -/
abbrev Space (N : ℕ+) (S : Finset Label) := Rotor.Field N × Ratio.Block N S

abbrev reference (N : ℕ+) (S : Finset Label) : Measure (Space N S) :=
  volume.prod (Ratio.reference N S)

def amplitude (ρ : ℝ) (r : ℕ) : Space N S → ℝ :=
  tensor (ZeroMode.amplitude ρ r) (Ratio.field r)

theorem amplitude_pos (hρ : 0 < ρ) (hr : 0 < r) (p : Space N S) :
    0 < amplitude ρ r p :=
  mul_pos (ZeroMode.amplitude_pos hρ hr p.1) (Ratio.field_pos hr p.2)

theorem continuous_amplitude (N : ℕ+) (S : Finset Label) (ρ : ℝ) (r : ℕ) :
    Continuous (amplitude (N := N) (S := S) ρ r) :=
  continuous_tensor (ZeroMode.continuous_amplitude N ρ r) (Ratio.continuous_field N S r)

def cross (N : ℕ+) (S : Finset Label) (r R : ℕ) :=
  ∫ z, Ratio.field r z * Ratio.field R z ∂Ratio.reference N S

def tail (N : ℕ+) (S : Finset Label) (r R : ℕ) :=
  Real.exp (Shape.d N * (Shape.B ((r+R)/2) - (Shape.B r + Shape.B R) / 2)) / cross N S r R

def shifted (g : H N) (x : Rotor.Field N) (τ : Momentum → ℂ) (p : Space N S) :=
  (ZeroMode.turn g⁻¹ x p.1, Ratio.turn g⁻¹ (fun k => conj (τ k)) p.2)

def forward (g : H N) (x : Rotor.Field N) (τ : Momentum → ℂ) (p : Space N S) : Space N S :=
  (ZeroMode.affine g x p.1, Ratio.turn g τ p.2)

theorem continuous_shifted (S : Finset Label) (g : H N) (x : Rotor.Field N) (τ : Momentum → ℂ) :
    Continuous (shifted (S := S) g x τ) :=
  ((ZeroMode.continuous_turn g⁻¹ x).comp continuous_fst).prodMk
    ((Ratio.continuous_turn S _ _).comp continuous_snd)

theorem continuous_forward (S : Finset Label) (g : H N) (x : Rotor.Field N) (τ : Momentum → ℂ) :
    Continuous (forward (S := S) g x τ) :=
  ((ZeroMode.continuous_affine g x).comp continuous_fst).prodMk
    ((Ratio.continuous_turn S _ _).comp continuous_snd)

theorem shifted_forward (g : H N) (x : Rotor.Field N) (hn : ∀ k, ‖τ k‖ = 1) (p : Space N S) :
    shifted g x τ (forward g x τ p) = p := by
  simp only [shifted, forward, ZeroMode.affine_eq_undo, ZeroMode.turn_undo,
    Ratio.turn_inverse g hn]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation
end
