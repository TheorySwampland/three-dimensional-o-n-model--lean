module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Collision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Critical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Moving
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial
import Mathlib.Tactic.FieldSimp

/-! The hypotheses used by the radial wall comparison follow from
a single primary cluster. Fixing any positive scale ratio first gives
the same law, the same magnetic kernel, and a common unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical NonGaussian MeasureTheory Filter
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap Stress.Fixed.Gap.Screen
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Insertion.Radial
open scoped Topology InnerProductSpace Classical

open Uniqueness (Realizes)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ : ℝ} {n : ℕ → ℕ}

variable {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : Realizes ν S p u Q) (hs : Scales Q Δ)

include hν hS hp h hs

theorem along {t : ℝ} (ht : 0 < t) (hn : ∀ j, 0 < n j)
    (hr : Tendsto (fun j => (n j:ℝ) / u j) atTop (𝓝 t)) :
    Tendsto (fun j => law ν S (probeUnit ν S p) (mesh (n j))) atTop (𝓝 Q) := by
  let r : Spacing := ⟨t⁻¹,inv_pos.mpr ht⟩
  let v : ℕ → Spacing := fun j => ⟨((n j:ℝ)/u j)⁻¹,
    inv_pos.mpr (div_pos (Nat.cast_pos.mpr (hn j)) (Nat.cast_pos.mpr (h.pos j)))⟩
  have hv : Tendsto v atTop (𝓝 r) := tendsto_subtype_rng.mpr (hr.inv₀ ht.ne')
  have hl := (Orbit.moving_mesh hν hS hp
    (vanishing_reciprocal h.strict h.pos) h.limit.1 hv).1
  rw [Orbit.act_eq_of_scales hν hS hp h.cluster hs] at hl
  refine hl.congr fun j => congrArg (law ν S (probeUnit ν S p)) (Subtype.ext ?_)
  have hu : (0:ℝ) < u j := Nat.cast_pos.mpr (h.pos j)
  have hm : (0:ℝ) < n j := Nat.cast_pos.mpr (hn j)
  rw [mesh_val (hn j)]
  change ((n j:ℝ)/u j)⁻¹ * (u j:ℝ)⁻¹ = (n j:ℝ)⁻¹
  field_simp

theorem critical (hc : Conformal (Magnetic.kernel Q) Δ) :
    FiniteDimensional ℝ (Mode.low (Rigid.normalizedKernel Q) Δ) ∧
      ∃ z : Spacing → Spacing, ∀ (n : ℕ → ℕ) {t : ℝ}, 0 < t → (∀ j, 0 < n j) →
        Tendsto n atTop atTop → Tendsto (fun j => (n j:ℝ) / u j) atTop (𝓝 t) →
        Row ν z (Rigid.normalizedKernel Q) Δ n := by
  obtain ⟨hh,hf,_⟩ := Thermal.Dose.Sphere.Scale.critical hν hS hp h hs hc
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp h.cluster
  obtain ⟨L,U,hL,hU,he⟩ := calibration hν hS hp (Rigid.normalizer Q hu)
  refine ⟨hf 24,Collision.adjust (Rigid.normalizer Q hu) (probeUnit ν S p),?_⟩
  intro n t ht hn hn' hr
  have hm := he n hn hn'
  have hl := along hν hS hp h hs ht hn hr
  have hx := points hν hS hp hn' hl hu
  have hy := Rigid.normalized_limit hν hS hp (mesh_vanishing.comp hn') hl hu
  refine ⟨hν,hn',hh.conformal,hh.bounded,hx,
    ⟨U,hU,hm.mono fun _ h => h.2⟩,⟨L,hL,hm.mono fun _ h => h.1⟩,?_⟩
  exact hx.collision hn' hν hS hy (hg.normalized_moments hν hS hp h.cluster hs)
    (fun m l x hi => (hh.continuous m l x hi).continuousWithinAt) hL (hm.mono fun _ h => h.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
