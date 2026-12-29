module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Genuine

/-! Distant tests of physical vectors with any positive heat gap determine
matrix elements against a bounded operator of the true plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray

open Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Light.Plane (family Whole)
open scoped Topology ComplexInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (U : Ultrafilter ℕ) (i : Fin 2) (s : Bool)
open Light.Plane (toWhole time count nested_le Hilbert)

def Beyond (U : Ultrafilter ℕ) (t : ℕ → ℝ) (C : ℝ) (p : ℕ → ℕ) : Prop :=
  ∀ᶠ n in U, C * Real.exp (t n) ≤ (p n : ℝ)

def Remote (t : ℕ → ℝ) (B : Ambient ν U →L[ℂ] Ambient ν U) (x y : Ambient ν U) : Prop :=
  ∃ C : ℝ, ∀ p q, Beyond U t C p → Beyond U t C q →
    ⟪move hν U i s p x,B (move hν U i s q y)⟫ = 0

variable {U} {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    {B : Ambient ν U →L[ℂ] Ambient ν U} {r : ℝ}

include ht in
theorem unshift (hr : 0 < r) (x y : Ambient ν U)
    (h : Remote hν U i s t B (smooth hν U (count t r) x) (smooth hν U (count t r) y)) :
    ⟪smooth hν U (count t r) x,B (smooth hν U (count t r) y)⟫ = 0 := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨N,hN⟩ := reaches ht hr C
  exact matrix hν U i s (count_limit ht hr) (count_limit ht hr) x y B N
    (fun p hp => ⟨N,fun q hq => hC p q (hN p hp) (hN q hq)⟩)

variable {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "J" => toWhole hν hW ht
local notation "A" => time hν (nested_le U hW) ht ((r:ℂ)*Complex.I)

theorem heated (hr : 0 < r) (x y : H)
    (h : Remote hν U i s t B (J (A x)) (J (A y))) :
    ⟪J (A x),B (J (A y))⟫ = 0 := by
  rw [Light.Plane.toWhole_heat hν hW ht hr, Light.Plane.toWhole_heat hν hW ht hr] at h ⊢
  exact unshift hν i s ht hr (J x) (J y) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray
end
