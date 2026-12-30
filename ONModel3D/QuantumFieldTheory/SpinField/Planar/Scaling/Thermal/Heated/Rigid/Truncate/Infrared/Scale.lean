module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint

/-! Samples at an integer observation width on a thermal realization of an infrared law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}

/-- The observation mesh need only be asymptotically reciprocal to the integer width. -/
structure Scale (S : LatticeFamily) (Q : FieldLaw 2) (Δ : ℝ) where
  raw : IsRawField S
  hs : Scales Q Δ
  b : ℕ → Length.Band
  a : ℕ → Spacing
  z : ℕ → Spacing
  u : ℕ → ℕ
  pos : ∀ i, 0 < u i
  realized : Reheat.Realization S b a z Q
  width : Tendsto (fun i => (a i).val * (u i:ℝ)) atTop (𝓝 1)

namespace Scale

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ)

def β (i : ℕ) : ℝ := m.b i

def law (i : ℕ) := XY.freeState (m.b i)

def unit (i : ℕ) := r.unit.val * (m.z i).val

def atSite (i : ℕ) := position (reciprocal (m.u i) (m.pos i))

theorem unit_pos (i : ℕ) : 0 < m.unit r i := mul_pos r.unit.property (m.z i).property

theorem rows (i : ℕ) : Row (m.β i) (m.law i) := .of_band (m.b i)

theorem late : Tendsto m.u atTop atTop :=
  tendsto_PNat_val_atTop_atTop.comp (Infrared.Endpoint.width_top
    (p := fun i => ⟨m.u i,m.pos i⟩) m.realized.fine m.width)

theorem level : Ground.Level m.u m.β m.law :=
  ⟨m.late,m.pos,Eventually.of_forall m.rows⟩

theorem mass : Tendsto (fun i => (m.u i:ℝ) * Thermal.m (m.β i)) atTop (𝓝 0) := by
  have h := m.width.mul m.realized.mass
  rw [mul_zero] at h
  refine h.congr fun i => ?_
  change (m.a i).val * (m.u i:ℝ) * ((m.a i).val⁻¹ * Thermal.m (m.b i)) =
    (m.u i:ℝ) * Thermal.m (m.b i)
  have ha : 0 < (m.a i).val := (m.a i).property
  field_simp

def Tracks (a : Word) (x : ℕ → Fin a.length → Site) : Prop :=
  Tendsto (fun i => m.atSite i ∘ x i) atTop (𝓝 a.point)

def round (a : Word) (i : ℕ) := Collision.cell (reciprocal (m.u i) (m.pos i)) ∘ a.point

theorem tracks_round (a : Word) : m.Tracks a (m.round a) := by
  have ha : Vanishing (fun i => reciprocal (m.u i) (m.pos i)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp m.late)
  exact Equator.Magnetic.rounded_limit ha tendsto_const_nhds

def sample (a : Word) (x : ℕ → Fin a.length → Site) (i : ℕ) : Observable :=
  Heat.Component.test (m.unit r i) a.label (x i)

theorem continuous_sample (a : Word) (x : ℕ → Fin a.length → Site) (i : ℕ) :
    Continuous (m.sample r a x i) := by
  unfold sample Heat.Component.test
  fun_prop

def Represents (l : ℕ → Observable → ℝ) (W : Ultrafilter ℕ) (y : Magnetic r.K Δ) : Prop :=
  ∀ (a : Word) (x : ℕ → Fin a.length → Site), m.Tracks a x →
    Tendsto (fun i => l i (m.sample r a x i)) W
      (𝓝 ⟪y,vector (magneticExtension r.K) Δ a⟫_ℝ)

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR
end
