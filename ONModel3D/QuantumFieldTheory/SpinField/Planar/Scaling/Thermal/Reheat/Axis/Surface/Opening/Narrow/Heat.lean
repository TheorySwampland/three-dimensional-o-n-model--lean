module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position.Displacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Exchange.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Projection

/-! Close the heat gap in the thermal ultraproduct. The resulting
regular projection intertwines the genuine and physical readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Loop.Time
open Light (Index mesh)
open Light.Ultra (operator operators vector)
open Light.Plane (nested nested_le count)
open Light.Recover (pullback pullback_inner)
open Surface.Plane (Hilbert toWhole observe time)
open Surface.Plane.Cone.Ray (Ambient smooth)
open Recovery.Plane.Sheet.Exchange (gap gap_inner projected)
open scoped ComplexInnerProductSpace
open Recovery.Plane.Cone.Ray (evolution_heat_limit adjoint_embedding)
open Complex (I)
open scoped Topology

section Regular

variable (χ : ℕ → Band)
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)

def regular (t : ℕ → ℝ) : Ambient χ U →L[ℂ] Ambient χ U :=
  Light.Recover.pullback (Surface.Plane.embed χ hv) ((Surface.Plane.clock χ t).regular V).starProjection

theorem heat_limit {t : ℕ → ℝ} (ht : Tendsto t U atTop) (x : Ambient χ U) :
    Tendsto (fun s : ℝ => smooth χ U (Light.Plane.count t s) x) (𝓝[>] 0)
      (𝓝 (regular χ hv t x)) := by
  let e := Surface.Plane.embed χ hv
  let D := Surface.Plane.clock χ t
  have ht' := evolution_heat_limit D V (e x)
  have hp := e.toContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp ht'
  change Tendsto (fun s : ℝ => e.toContinuousLinearMap.adjoint (D.evolution V ((s:ℂ)*I) (e x)))
    (𝓝[>] 0) (𝓝 (regular χ hv t x)) at hp
  refine hp.congr' ?_
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := eventually_mem_nhdsWithin
  filter_upwards [hpos] with s hs
  have he : D.evolution V ((s:ℂ)*I) (e x) = e (smooth χ U (Light.Plane.count t s) x) :=
    Surface.Plane.clock_embed χ hv ht hs x
  rw [he,adjoint_embedding]

theorem regular_inner (t : ℕ → ℝ) (x y : Ambient χ U) :
    ⟪x,regular χ hv t y⟫ = ⟪regular χ hv t x,y⟫ := by
  let e := Surface.Plane.embed χ hv
  let P := ((Surface.Plane.clock χ t).regular V).starProjection
  change ⟪x,e.toContinuousLinearMap.adjoint (P (e y))⟫ =
    ⟪e.toContinuousLinearMap.adjoint (P (e x)),y⟫
  rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_left]
  exact (Submodule.inner_starProjection_left_eq_right _ _ _).symm

end Regular

variable (χ : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert χ (nested_le U hW) ht
local notation "J" => toWhole χ hW ht
local notation "obs" => observe χ (nested_le U hW) ht
local notation "ρX" => Surface.Plane.Edge.genuine χ W
local notation "R₀" => regular χ (nested_le U hW) t

theorem regular_read {P : Light.Patch} {X : operators Light.Wave.Layer}
    (hP : Light.Plane.Framed (nested U W) t P) (hX : Light.Wave.On (nested U W) P X) (x : H) :
    R₀ (operator U (ρX X) (J x)) = J (obs X x) := by
  have hc := (J).continuous.continuousAt.tendsto.comp
    (Surface.Plane.Cone.Ray.time_limit χ (nested_le U hW) ht (obs X x))
  refine tendsto_nhds_unique (heat_limit χ (nested_le U hW) ht _) (hc.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact Surface.Plane.toWhole_observe_heat χ hW ht hs hP hX x

include hW ht in
theorem gap_zero {A B : Ambient χ U →L[ℂ] Ambient χ U} {x y : Ambient χ U}
    (h : Tendsto (fun s : ℝ => ⟪x,A (smooth χ U (count t s) (B y))⟫ -
      ⟪x,B (smooth χ U (count t s) (A y))⟫) (𝓝[>] 0) (𝓝 0)) :
    ⟪x,gap A R₀ B y⟫ = 0 := by
  rw [gap_inner]
  apply tendsto_nhds_unique _ h
  exact (tendsto_const_nhds.inner (𝕜 := ℂ) (A.continuous.continuousAt.tendsto.comp
    (heat_limit χ (nested_le U hW) ht (B y)))).sub
    (tendsto_const_nhds.inner (𝕜 := ℂ) (B.continuous.continuousAt.tendsto.comp
      (heat_limit χ (nested_le U hW) ht (A y))))

variable {X : operators Light.Wave.Layer}
    (hx : ∀ᶠ p : Index in nested U W, star (X.val p) = X.val p)

include χ hW hx

theorem row_star : star (operator U (ρX X)) = operator U (ρX X) := by
  rw [← Surface.Plane.genuine_pullback χ hW X, ← Light.Recover.pullback_star]
  exact congrArg (Light.Recover.pullback (Surface.Plane.embed χ (nested_le U hW)))
    (Light.Ultra.operator_adjoint (nested U W) (A := X) (B := X)
      (hx.mono fun _ h => h.symm)).symm

theorem obs_star : star (obs X) = obs X := by
  rw [← Surface.Plane.realize_observe,← Light.Recover.pullback_star]
  exact congrArg (Light.Recover.pullback (Surface.Plane.realize χ (nested_le U hW) ht))
    (Light.Ultra.operator_adjoint (nested U W) (A := X) (B := X)
      (hx.mono fun _ h => h.symm)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow
end
