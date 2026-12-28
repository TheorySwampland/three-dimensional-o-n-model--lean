module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Relative.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Chart

/-! Canonical normalization of an arbitrary recovered radial
resolution. Changing the values on colliding configurations is
unnecessary for any of the three sector tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open QFTInfra.Foundation QFTInfra.CFT
open Equator.Rigid (line normalizedKernel)
open Crossing Crossing.Mobius
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ : ℝ} {μ : Crossing.Spectrum} (d : Radial Q Δ μ)
include d

theorem axial_pos : 0 < line Q 1 := by
  rw [d.line one_pos,Real.one_rpow]
  exact one_div_pos.mpr (sq_pos_of_pos d.unit.property)

theorem axial_norm : (Real.sqrt (line Q 1))⁻¹ = d.unit.val := by
  rw [d.line one_pos,Real.one_rpow,one_div,Real.sqrt_inv,Real.sqrt_sq d.unit.property.le,
    inv_inv]

theorem normalized {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n} (hx : Function.Injective x) :
    normalizedKernel Q n l x = d.K n l x := by
  unfold normalizedKernel
  erw [axial_norm d,d.probe_kernel l hx,mul_div_cancel₀ _ (pow_pos d.unit.property _).ne']

theorem patterns (s : Fin 4 → ℝ) {z : ℂ} (hz : Interior z) :
    Crossing.pattern (normalizedKernel Q 4) Δ s z = Crossing.pattern (d.K 4) Δ s z := by
  unfold Crossing.pattern
  refine congrArg ((4 * ‖z‖)^(2*Δ) * ·) (Finset.sum_congr rfl fun l _ => ?_)
  exact congrArg (Crossing.polarization s l * ·)
    (normalized d l (point_injective.comp hz.frame_injective))

theorem conformal : Conformal (normalizedKernel Q) Δ := by
  intro n l x hx
  rw [normalized d l hx]
  constructor
  · intro U b a hU ha
    have hu : Function.Injective (fun i => a • U.mulVec (x i) + b) := by
      intro i j he
      have hh := smul_right_injective (Point 2) ha.ne' (add_right_cancel he)
      have he' := congrArg (U.transpose.mulVec) hh
      rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hU,Matrix.one_mulVec,Matrix.one_mulVec] at he'
      exact hx he'
    rw [normalized d l hu]
    exact (d.conformal n l x hx).1 U b a hU ha
  intro hn
  have hi := Stress.Insertion.Radial.inv_injective.comp hx
  change normalizedKernel Q n l (inversion ∘ x) = _
  rw [normalized d l hi]
  exact (d.conformal n l x hx).2 hn

theorem canonical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    ∃ r : Radial Q Δ μ, r.K = normalizedKernel Q := by
  have hu := axial_pos d
  obtain ⟨M,_,hm,hk⟩ := Equator.Rigid.normalized_reconstruction hν hS hp hQ hu
  refine ⟨⟨⟨_,inv_pos.mpr (Real.sqrt_pos.mpr hu)⟩,M,_,hm.1,hk,conformal d,
    Equator.Rigid.normalized_axis hν hS hp hQ hu,?_,d.spin,d.lower,d.upper⟩,rfl⟩
  refine ⟨d.resolution.integrable,?_,?_,?_⟩
  · exact fun z hz => (patterns d _ hz).trans (d.resolution.alternate z hz)
  · exact fun z hz => (patterns d _ hz).trans (d.resolution.reverse z hz)
  exact fun z hz => (patterns d _ hz).trans (d.resolution.equal z hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary
end
