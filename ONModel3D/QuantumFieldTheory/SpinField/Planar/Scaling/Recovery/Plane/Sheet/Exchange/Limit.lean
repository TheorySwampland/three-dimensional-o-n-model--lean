module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Exchange.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Time

/-! Close the middle heat gap using strong convergence of the actual plane evolution. -/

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

open Cone.Ray (regular heat_limit)

local notation "R₀" => regular hν (nested_le U hW) t

theorem regular_read {P : Light.Patch} {X : operators Light.Wave.Layer}
    (hP : Light.Plane.Framed (nested U W) t P) (hX : Light.Wave.On (nested U W) P X) (x : H) :
    R₀ (operator U (ρX X) (J x)) = J (obs X x) := by
  have hc := (J).continuous.continuousAt.tendsto.comp
    (Cone.Ray.time_limit hν (nested_le U hW) ht (obs X x))
  refine tendsto_nhds_unique (heat_limit hν (nested_le U hW) ht _) (hc.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact Light.Plane.toWhole_observe_heat hν hW ht hs hP hX x

include hW ht in
theorem gap_zero {A B : Ambient ν U →L[ℂ] Ambient ν U} {x y : Ambient ν U}
    (h : Tendsto (fun s : ℝ => ⟪x,A (smooth hν U (count t s) (B y))⟫ -
      ⟪x,B (smooth hν U (count t s) (A y))⟫) (𝓝[>] 0) (𝓝 0)) :
    ⟪x,gap A R₀ B y⟫ = 0 := by
  rw [gap_inner]
  apply tendsto_nhds_unique _ h
  exact (tendsto_const_nhds.inner (𝕜 := ℂ) (A.continuous.continuousAt.tendsto.comp
    (heat_limit hν (nested_le U hW) ht (B y)))).sub
    (tendsto_const_nhds.inner (𝕜 := ℂ) (B.continuous.continuousAt.tendsto.comp
      (heat_limit hν (nested_le U hW) ht (A y))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Exchange
end
