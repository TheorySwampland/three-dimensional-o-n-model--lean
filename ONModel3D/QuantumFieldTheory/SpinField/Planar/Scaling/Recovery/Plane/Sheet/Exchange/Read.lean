module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Physical

/-! Read both the actual row operator and the transferred horizontal slab on the same whole-plane realization. -/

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

theorem genuine_inner (X : operators Light.Wave.Layer) (x y : H) :
    ⟪x,obs X y⟫ = ⟪J x,operator U (ρX X) (J y)⟫ := by
  rw [Light.Plane.observe_inner,← Light.Plane.embed_toWhole hν hW ht x,
    ← Light.Plane.embed_toWhole hν hW ht y,← Light.Recover.pullback_inner,
    Light.Plane.genuine_pullback hν hW]

theorem read_inner {B : ℕ → Whole ν →L[ℂ] Whole ν} (hB : ∀ n, ‖B n‖ ≤ 1) (x y : H) :
    ⟪x,obs (Transfer.layer B hB) y⟫ =
      ⟪J x,operator U (Transfer.whole B hB) (J y)⟫ := by
  rw [Light.Plane.observe_inner,← Light.Plane.embed_toWhole hν hW ht x,
    ← Light.Plane.embed_toWhole hν hW ht y,Transfer.intertwine hν (nested_le U hW) hB,
    LinearIsometry.inner_map_map]

variable {X : operators Light.Wave.Layer}
    (hx : ∀ᶠ p : Index in nested U W, star (X.val p) = X.val p)

include hν hW hx

theorem row_star : star (operator U (ρX X)) = operator U (ρX X) := by
  rw [← Light.Plane.genuine_pullback hν hW X, ← Light.Recover.pullback_star]
  exact congrArg (Light.Recover.pullback (Light.Plane.embed hν (nested_le U hW)))
    (Light.Ultra.operator_adjoint (nested U W) (A := X) (B := X)
      (hx.mono fun _ h => h.symm)).symm

theorem obs_star : star (obs X) = obs X := by
  rw [← Light.Plane.realize_observe,← Light.Recover.pullback_star]
  exact congrArg (Light.Recover.pullback (Light.Plane.realize hν (nested_le U hW) ht))
    (Light.Ultra.operator_adjoint (nested U W) (A := X) (B := X)
      (hx.mono fun _ h => h.symm)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Exchange
end
