module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Protect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Axial.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Borchers.Nested

/-! Separation and dual cyclicity on bounded windows of the physical plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Protect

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

open Light.Plane (compactNet localNet localNet_le_compact)
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Support

theorem bounded {D : Set ℂ} (hd : Bornology.IsBounded D)
    {X : H →L[ℂ] H} (hX : X ∈ compactNet hν hV ht D) (hz : X Ω = 0) :
    X = 0 :=
  separating hν hW ht (Lower.Surface.axial hν hW ht) hd hX hz

theorem local_bounded {D : Set ℂ} (hd : Bornology.IsBounded D)
    {X : H →L[ℂ] H} (hX : X ∈ localNet hν hV ht D) (hz : X Ω = 0) :
    X = 0 :=
  bounded hν hW ht hd (localNet_le_compact hν hV ht D hX) hz

theorem dual_cyclic {D : Set ℂ} (hd : Bornology.IsBounded D) :
    Cyclic (localNet hν hV ht D).commutant Ω := by
  apply Lower.Splitting.cyclic_of_projection
  let A := localNet hν hV ht D
  apply local_bounded hν hW ht hd (A.sub_mem (A.one_mem) (projection_mem A Ω))
  rw [sub_apply,one_apply_eq_self,projection_fixed A Ω (home A Ω),sub_self]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Protect
end
