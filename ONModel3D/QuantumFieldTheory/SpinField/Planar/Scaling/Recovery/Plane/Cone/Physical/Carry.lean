module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Net

/-! Transport a local family of whole-plane matrices and read it in the translated rectangle. -/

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
open Light.Plane (InRect)

theorem translate_apply (U : Ultrafilter ℕ) (d : ℕ → Sweep.Site)
    (T : operators (family ν)) (x : Ambient ν U) :
    operator U (translatedReading hν d T) (motion hν U d x) =
      motion hν U d (operator U T x) := by
  suffices operator U (translatedReading hν d T) * motion hν U d =
      motion hν U d * operator U T from DFunLike.congr_fun this x
  apply Light.Ultra.operator_ext U
  intro ξ
  change operator U (translatedReading hν d T) (motion hν U d (vector U ξ)) =
    motion hν U d (operator U T (vector U ξ))
  rw [motion_vector,Light.Ultra.operator_vector,Light.Ultra.operator_vector,motion_vector]
  apply congrArg (vector U)
  apply Subtype.ext
  funext n
  exact transport_fixed_apply hν (d n) (T.val n) (ξ.val n)

include hW ht in
theorem carry (y : ℂ) {D : Set ℂ} (hd : IsOpen D)
    {B : ℕ → Finset Sweep.Site} {K : ℝ} {T : operators (family ν)}
    (hB : InRect V∞ t ((·+y) ⁻¹' D) (fun n _ => B n))
    (hT : ∀ n, Light.Edge.Fixed hν (B n) K (T.val n)) :

    let P := shiftPatch (Position.offset t y) (fun n _ => B n)
    InRect V∞ t D P ∧ ∃ Y : operators Light.Wave.Layer, Light.Wave.On V∞ P Y ∧
      Light.Edge.genuine ν W Y = translatedReading hν (Position.offset t y) T := by
  let d := Position.offset t y
  let R := translatedReading hν d T
  let B' (n : ℕ) := (B n).map (Equiv.addLeft (d n)).toEmbedding
  have hf (n : ℕ) : Light.Edge.Fixed hν (B' n) K (R.val n) :=
    fixed_transport hν (d n) (hT n)
  obtain ⟨Y,hY,hy,_⟩ := digit_lift hν U hW hf
  exact ⟨shift_inRect hV (offset_limit ht y) hd hB,Y,hY,hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical
end
