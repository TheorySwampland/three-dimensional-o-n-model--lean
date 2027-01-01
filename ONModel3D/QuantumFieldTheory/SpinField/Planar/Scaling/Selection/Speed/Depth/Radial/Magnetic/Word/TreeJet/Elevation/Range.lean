module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation.Geometry
import Mathlib.Tactic.Linarith

/-! The actual measured radius and the hidden radius differ by at most a factor fixed by the aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open Reference Recovery.Letter
open Block (width center region)
open Layout (Room diameter)
open scoped Classical

variable {m N L j d r : ℕ} {p x : Site} {a : Signal.Mark} {ρ q : Spacing}

def price (ρ : Spacing) : ℝ := (⌈32/ρ.val⌉₊:ℝ)+1

theorem range (hρ : ρ.val ≤ 1) (hd : 320 ≤ diameter ρ a)
    (hq : |q.val⁻¹ / width L - (a.2.1:ℝ)| ≤ 1) :
    height L (diameter ρ a) ≤ meshRadius q ∧
    (meshRadius q:ℝ) ≤ price ρ * height L (diameter ρ a) := by
  let d := diameter ρ a
  have hd₁ : (d:ℝ) ≤ (a.2.1:ℝ) :=
    (Layout.diameter_le ρ a).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)
  have hd₂ : 16*(d/16) ≤ a.2.1 := (Nat.mul_div_le d 16).trans (Nat.cast_le.mp hd₁)
  have hd₃ : a.2.1 ≤ ⌈32/ρ.val⌉₊ * (d/16) := by
    have hp : ρ.val * a.2.1 < (d:ℝ)+1 := Nat.lt_floor_add_one _
    have ht : d+1 ≤ 32*(d/16) := by change 320 ≤ d at hd; omega
    have hu : (d:ℝ)+1 ≤ 32*(↑(d/16:ℕ):ℝ) := by exact_mod_cast ht
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil (32/ρ.val)) (Nat.cast_nonneg _))
    rw [div_mul_eq_mul_div,le_div_iff₀ ρ.property,mul_comm]
    exact hp.le.trans hu
  have he := Nat.mul_le_mul_right (width L) hd₂
  have hf := Nat.mul_le_mul_right (width L) hd₃
  rw [mul_assoc] at he hf
  have hw := wide hd L
  have h := Magnet.distance he hf (by change 20*width L ≤ d/16*width L at hw; omega) hq
  exact ⟨h.1,h.2.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation
end
