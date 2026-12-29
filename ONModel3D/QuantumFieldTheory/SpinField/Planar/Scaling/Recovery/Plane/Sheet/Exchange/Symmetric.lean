module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Exchange.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Symmetric

/-! Symmetrize the first operator after passing to the physical commutant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Exchange

open Filter MeasureTheory StatisticalMechanics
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
local notation "obs" => observe hν (nested_le U hW) ht
local notation "ρX" => Light.Edge.genuine ν W

local notation "hV" => nested_le U hW

theorem symmetric {B : ℕ → Whole ν →L[ℂ] Whole ν} (hB : ∀ n, ‖B n‖ ≤ 1)
    {P : Light.Patch} {X : operators Light.Wave.Layer}
    (hP : Light.Plane.Framed (nested U W) t P) (hX : Light.Wave.On (nested U W) P X)
    (hx : ∀ᶠ p : Index in nested U W, star (X.val p) = X.val p)
    {i : Fin 2} {b : Bool}
    (hc : Compared hν t i b (operator U (Transfer.whole B hB)) (operator U (ρX X))) :
    Commute (symm hν hV ht hB) (Light.Plane.read hν hV ht X) := by
  have h := average_commute (commute hν hW ht hB hP hX hx hc) (obs_star hν hW ht hx)
  have he : star (obs (Transfer.layer B hB)) =
      obs (Transfer.layer (fun n => (B n).adjoint)
        (fun n => (ContinuousLinearMap.adjoint.norm_map (B n)).trans_le (hB n))) :=
    read_adjoint hν hV ht hB
  rw [he] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Exchange
end
