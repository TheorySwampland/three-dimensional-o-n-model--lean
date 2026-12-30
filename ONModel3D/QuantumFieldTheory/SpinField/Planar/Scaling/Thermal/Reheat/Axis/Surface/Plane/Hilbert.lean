module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Restrict

/-! The vacuum sector at moving temperature. Each local operator is
the compression of a genuine sequence of finite digit matrices.
The frame condition refers to physical coordinates on every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra Recover
open Light.Plane (Framed At InRect readings)

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (b : ℕ → Band) (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

def physical : Submodule ℂ ((clock b t).regular V) :=
  Sector.sector (clock b t) V (ground b hv ht) (readings V t)

theorem physical_closed : IsClosed (physical b hv ht : Set ((clock b t).regular V)) :=
  Sector.closed _ _ _ _

instance physical_complete : CompleteSpace (physical b hv ht) :=
  (physical_closed b hv ht).completeSpace_coe

def Hilbert := ↥(physical b hv ht)

instance : NormedAddCommGroup (Hilbert b hv ht) :=
  inferInstanceAs (NormedAddCommGroup (physical b hv ht))

instance : InnerProductSpace ℂ (Hilbert b hv ht) :=
  inferInstanceAs (InnerProductSpace ℂ (physical b hv ht))

instance : CompleteSpace (Hilbert b hv ht) :=
  inferInstanceAs (CompleteSpace (physical b hv ht))

def inject : Hilbert b hv ht →ₗᵢ[ℂ] (clock b t).regular V := (physical b hv ht).subtypeₗᵢ

theorem inject_mem (x : Hilbert b hv ht) : inject b hv ht x ∈ physical b hv ht :=
  (show physical b hv ht from x).property

theorem inject_onto {x : (clock b t).regular V} (hx : x ∈ physical b hv ht) :
    ∃ y, inject b hv ht y = x :=
  ⟨(⟨x,hx⟩ : physical b hv ht),rfl⟩

def origin : Hilbert b hv ht :=
  (⟨ground b hv ht,Sector.vacuum_mem _ _ _ _⟩ : physical b hv ht)

theorem origin_norm : ‖origin b hv ht‖ = 1 := ground_norm b hv ht

theorem inject_origin : inject b hv ht (origin b hv ht) = ground b hv ht := rfl

def realize : Hilbert b hv ht →ₗᵢ[ℂ] Ultra.Space V Wave.Layer :=
  into (clock b t) V (inject b hv ht)

theorem realize_origin : realize b hv ht (origin b hv ht) = vector V (state b) := rfl

def observe (X : operators Wave.Layer) : Hilbert b hv ht →L[ℂ] Hilbert b hv ht :=
  pullback (inject b hv ht) ((clock b t).compress V X)

theorem realize_observe (X : operators Wave.Layer) :
    pullback (realize b hv ht) (operator V X) = observe b hv ht X :=
  pullback_compress _ _ _ _

theorem star_observe (X : operators Wave.Layer) :
    star (observe b hv ht X) = observe b hv ht (dagger X) := by
  rw [← realize_observe,← realize_observe,← pullback_star,
    operator_adjoint V (A := X) (B := dagger X) (.of_forall fun _ => rfl)]

abbrev localNet := rectNet t (realize b hv ht)

abbrev compactNet := broadNet t (realize b hv ht)

variable {P : Light.Patch} {X : operators Wave.Layer} {D : Set ℂ}

theorem observe_mem (hp : InRect V t D P) (hx : Wave.On V P X) :
    observe b hv ht X ∈ localNet b hv ht D := by
  rw [← realize_observe]
  exact mem_rectNet _ hp hx

theorem inject_pullback {T : (clock b t).regular V →L[ℂ] (clock b t).regular V}
    {x : Hilbert b hv ht} (hx : T (inject b hv ht x) ∈ physical b hv ht) :
    T (inject b hv ht x) = inject b hv ht (pullback (inject b hv ht) T x) :=
  pullback_subtype (K := physical b hv ht) (X := T) (x := x) hx

theorem inject_observe (hp : Framed V t P) (hx : Wave.On V P X) (x : Hilbert b hv ht) :
    (clock b t).compress V X (inject b hv ht x) =
      inject b hv ht (observe b hv ht X x) :=
  inject_pullback b hv ht (Sector.compress_mem _ _ _ (readings V t)
    ⟨P,hp,hx⟩ (inject_mem b hv ht x))

theorem observe_inner (X : operators Wave.Layer) (x y : Hilbert b hv ht) :
    ⟪x,observe b hv ht X y⟫_ℂ =
      ⟪realize b hv ht x,operator V X (realize b hv ht y)⟫_ℂ := by
  rw [← realize_observe,pullback_inner]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
