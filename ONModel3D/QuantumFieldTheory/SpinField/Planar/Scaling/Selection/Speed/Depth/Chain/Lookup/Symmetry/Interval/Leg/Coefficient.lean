module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Projection
import Mathlib.Tactic.Linarith

/-! Take half the trace against the two orthonormal magnetic
states at the center. The ball radius restores the physical unit
and gives a uniform square-mean bound on every two readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Reference MeasureTheory Critical
open Selection.Letter.Packet.Field.Radial (System Ambient)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Recovery.Letter
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {A : Type} [Fintype A]

def weight (Δ : ℝ) := ball.val ^ Δ

theorem weight_pos (Δ : ℝ) : 0 < weight Δ :=
  Real.rpow_pos_of_pos ball.property _

def amplitude (s : System Q Δ) (j : Fin 2) : Ambient Q →L[ℝ] ℝ :=
  weight Δ • ((innerSL ℝ (Stress.Fusion.Odd.Magnet.state (normalizedKernel Q) Δ j)).comp (read s))

theorem amplitude_eq (s : System Q Δ) (j : Fin 2) (x : Ambient Q) :
    amplitude s j x = weight Δ *
      ⟪read s x,Stress.Fusion.Odd.Magnet.state (normalizedKernel Q) Δ j⟫ := by
  rw [real_inner_comm]
  rfl

theorem amplitude_bound (s : System Q Δ) (j : Fin 2) (x : Ambient Q) :
    |amplitude s j x| ≤ weight Δ * ‖x‖ := by
  rw [amplitude_eq,abs_mul,abs_of_pos (weight_pos Δ)]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (weight_pos Δ).le
  rw [s.geometry.orthonormal.norm_eq_one,mul_one]
  exact read_norm s x

def entry (s : System Q Δ) (P : Reader (A × Tag.Bits)) (i j : Fin 2) : ℝ :=
  amplitude s j (vector Q P i)

def coefficient (s : System Q Δ) (P : Reader (A × Tag.Bits)) : ℝ :=
  (entry s P 0 0 + entry s P 1 1) / 2

theorem entry_bound (s : System Q Δ) (P V : Reader (A × Tag.Bits)) (i j : Fin 2) :
    |entry s P i j - entry s V i j| ≤ weight Δ * distance (normalizedLaw Q) P V := by
  rw [entry,entry,← map_sub]
  exact (amplitude_bound s j _).trans
    (mul_le_mul_of_nonneg_left (vector_difference Q P V i) (weight_pos Δ).le)

theorem bound (s : System Q Δ) (P V : Reader (A × Tag.Bits)) :
    |coefficient s P - coefficient s V| ≤ weight Δ * distance (normalizedLaw Q) P V := by
  rw [abs_le,coefficient,coefficient]
  obtain ⟨h₀,h₁⟩ := abs_le.mp (entry_bound s P V 0 0)
  obtain ⟨h₂,h₃⟩ := abs_le.mp (entry_bound s P V 1 1)
  constructor <;> linarith

theorem projection (s : System Q Δ) (T : Reader (A × Tag.Bits))
    (U : ℝ → Reader (A × Tag.Bits)) (r : ℝ)
    (Γ : Reader (A × Tag.Bits) → Reader (A × Tag.Bits)) :
    Projection (normalizedLaw Q) T U (coefficient s T) r (weight Δ) Γ (coefficient s) :=
  ⟨rfl,bound s _ _,fun _ _ _ _ => bound s _ _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
