module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Height

/-! The orbit of a cap around a small circle. In the definition
of an interval value, the last endpoint is counted only once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Set Real
open Latitude (height)

def disk (z : ℝ × ℝ) (r d φ : ℝ) :=
  {y : ℂ | cos r < height d φ (Level.orbit z • y)}

def cap (z : ℝ × ℝ) (d φ : ℝ) := disk z z.2 d φ

def polar (z : ℝ × ℝ) (r : ℝ) := disk z r 0 0

def upper (z : ℝ × ℝ) (d s t : ℝ) :=
  {y : ℂ | ∃ φ ∈ Icc s t, y ∈ cap z d φ}

def lower (z : ℝ × ℝ) (d s t : ℝ) :=
  {y : ℂ | ∀ φ ∈ Icc s t, y ∈ cap z d φ}

def join (z : ℝ × ℝ) (d s t : ℝ) := cap z d s ∪ cap z d t

def rise (F : Set ℂ → ℝ) (z : ℝ × ℝ) (d s t : ℝ) :=
  F (join z d s t) - F (cap z d s)

def straight (F : Set ℂ → ℝ) (z : ℝ × ℝ) (p : ℝ) :=
  rise F z (p/2) π 0

def distance (θ h : ℝ) := 2*arcsin (sin θ*sin (h/2))

def tilt (D : ℝ) (k : ℕ) := arcsin (sin (D/(2*(2:ℝ)^k))/sin (π/(2:ℝ)^k))

def limit (D : ℝ) := arcsin (D/(2*π))

def budget (F : Set ℂ → ℝ) (z : ℝ × ℝ) (d s t : ℝ) :=
  F (upper z d s t) - F (lower z d s t) - F (join z d s t) + F (cap z d t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
