module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Shift.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Shift.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Spherical
import Mathlib.Tactic.Ring

/-! The physical heat orbit of a spherical source is Lipschitz
at the origin. Its scalar right derivative is fixed by the scaling
dimension and the first derivative of the free energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Critical.Interaction NonGaussian
open Loop.Time
open Planar.Recovery.Plane (Realization stationary mirror_preserving)
open Planar.Recovery.Plane.Embedding (j j_heat)
open Sphere (vector vector_norm freeEnergy calibrate)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Q : FieldLaw 2} {x : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {Δ : ℝ}
    (r : Realization ρ ν.toMeasure Q x X (fun n => Planar.Recovery.Strong.Mesh.field S
      (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hd : Scales Q Δ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

theorem heat_bound (T : ℝ) :
    let ξ := vector r hν hS hp ha hl hd hu hv ht he T
    ∃ C : ℝ, ∀ s ∈ Ioc (0:ℝ) 1,
      ‖Light.Plane.time hν hv (ht.mono_left hu) ((s:ℂ)*Complex.I) ξ - ξ‖ ≤ C * s := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  have hn := law_ne_zero_of_second (cluster_unit hν hS hp hQ).2
  have hΔ := prepare_dimension hν hS hp hQ hd
  have h := calibrate hν hS hp hQ hd
  refine ⟨Real.exp (-(freeEnergy hν hS hp hQ hd T)/2) * Shift.bound h.2.1 T,fun s hs => ?_⟩
  dsimp only [vector]
  rw [j_heat r hν hS ha hl hn hu hv ht he hs.1,← map_sub,LinearIsometry.norm_map]
  exact Shift.state_dist hν hS ha hl hn h.2.1 h.2.2 hΔ T hs

theorem time_energy (hc : Conformal (Magnetic.kernel Q) Δ) (T : ℝ) :
    let ξ := vector r hν hS hp ha hl hd hu hv ht he T
    let F := freeEnergy hν hS hp ⟨a,ha,hl⟩ hd
    HasDerivWithinAt (fun s : ℝ =>
      (⟪ξ,Light.Plane.time hν hv (ht.mono_left hu) ((s:ℂ)*Complex.I) ξ⟫_ℂ).re)
      (-(Δ/(3*π)) * (T * deriv F T)) (Ici 0) 0 := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  have hΔ := prepare_dimension hν hS hp hQ hd
  have h := calibrate hν hS hp hQ hd
  have hz := mirror_preserving hν hS hl
  have hf := (Rigid.Special.Interior.system hν hS hp hQ hd hc).normalized
  have hh := Shift.scalar_deriv h.2.1 h.2.2 hΔ hz hf
    (fun s => stationary hν hS ha hl (Shift.tick s)) T
  refine hh.congr_of_mem (fun s hs => ?_) self_mem_Ici
  rcases eq_or_lt_of_le hs with rfl | hs'
  · rw [Complex.ofReal_zero,zero_mul,Light.Plane.time_zero,one_apply_eq_self,
      inner_self_eq_norm_sq_to_K,vector_norm,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_one,
      one_pow,Complex.one_re,Shift.partition_zero h.2.1 h.2.2 hΔ hz,← Real.exp_add,
      neg_add_cancel,Real.exp_zero]
  have hk := Sphere.vector_heat r hν hS hp ha hl hd hu hv ht he T T hs'
  dsimp only at hk
  rw [hk,Complex.ofReal_re,show ∀ y : ℝ, -(y+y)/2 = -y by intro y; ring]
  refine congrArg (Real.exp (-(freeEnergy hν hS hp hQ hd T)) * ·) ?_
  simp only [Shift.partition,Shift.joint,Shift.advance,Sphere.split,Shift.tick,mul_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap
