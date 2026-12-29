module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Carry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Time

/-! Identify translated observations on any specified vectors using positive heat tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light (Index mesh)
open Light.Ultra (operator operators vector)
open Light.Plane (nested nested_le Hilbert toWhole observe time count family Whole)
open Cone.Ray (Ambient smooth)
open scoped Topology ComplexInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "J" => toWhole hν hW ht
local notation "τ" => time hν (nested_le U hW) ht
local notation "Ω" => Light.Plane.origin hν (nested_le U hW) ht
local notation "V∞" => nested U W
local notation "hV" => nested_le U hW

open Cone.Position
open Light.Plane (InRect Framed localNet)
open Light.Wave (Layer On)

local notation "obs" => observe hν hV ht
local notation "ρX" => Light.Edge.genuine ν W
local notation "L[" y "]" => shift hν hW ht y

def Agrees (hν : IsFreeBoundaryState betaChi ν) (t : ℕ → ℝ)
    (T A : operators (family ν)) (x : Ambient ν U) : Prop :=
  ∀ s : ℝ, 0 < s → smooth hν U (count t s) (operator U T x) =
    smooth hν U (count t s) (operator U A x)

variable {X Y : operators Layer} {P Q : Light.Patch}

theorem compare_heat (y : ℂ) (hP : Framed V∞ t P) (hQ : Framed V∞ t Q)
    (hX : On V∞ P X) (hY : On V∞ Q Y)
    {T : operators (family ν)}
    (hy : ρX Y = translatedReading hν (Position.offset t y) T)
    (x : H) (h : Agrees hν t T (ρX X) (J x)) {s : ℝ} (hs : 0 < s) :
    τ ((s:ℂ)*Complex.I) (L[y] (obs X x)) = τ ((s:ℂ)*Complex.I) (obs Y (L[y] x)) := by

  have he : τ ((s:ℂ)*Complex.I) (L[y] (obs X x)) = L[y] (τ ((s:ℂ)*Complex.I) (obs X x)) :=
    DFunLike.congr_fun (shift_time hν hW ht y (z := (s:ℂ)*Complex.I)
      (by simpa using hs.le)).eq.symm _
  rw [he]
  apply (J).injective
  rw [embed_shift, Light.Plane.toWhole_observe_heat hν hW ht hs hP hX,
    Light.Plane.toWhole_observe_heat hν hW ht hs hQ hY, embed_shift,hy]
  change displacement hν U t y (smooth hν U (count t s) (operator U (ρX X) (J x))) =
    smooth hν U (count t s) (operator U (translatedReading hν (Position.offset t y) T)
      (motion hν U (Position.offset t y) (J x)))
  rw [← h s hs,translate_apply]
  exact DFunLike.congr_fun (displacement_smooth hν U t y (count t s)).eq _

theorem compare (y : ℂ) (hP : Framed V∞ t P) (hQ : Framed V∞ t Q)
    (hX : On V∞ P X) (hY : On V∞ Q Y)
    {T : operators (family ν)}
    (hy : ρX Y = translatedReading hν (Position.offset t y) T)
    (x : H) (h : Agrees hν t T (ρX X) (J x)) :
    L[y] (obs X x) = obs Y (L[y] x) := by
  apply tendsto_nhds_unique (Ray.time_limit hν hV ht _)
  refine (Ray.time_limit hν hV ht _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (compare_heat hν hW ht y hP hQ hX hY hy x h hs).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical
end
