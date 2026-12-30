module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Face
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-! Strong face transport transfers the lattice Markov identity.
Insert the indicator of a zero-record event to recover conditional
factorization for arbitrary real square-integrable readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open StatisticalMechanics CenterPlane
open Stiffness.Markov (lower upper)
open Recovery.Plane.Transport
open Recovery.Plane (halfSpace recordSpace future past face face_le)
open Recovery.Strong.Magnetic (info)
open Recovery.Separation.Boundary (Markov common)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Selection.Letter.Packet.Field.Plane.Projection (represents)
open Submodule
open scoped RealInnerProductSpace
open scoped Topology

section Factor

variable {Ω : Type*} {D E J : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

private theorem record_pair (hJ : J ≤ m)
    (h : ∀ x ∈ lpMeas ℝ ℝ D 2 ν, ∀ y ∈ lpMeas ℝ ℝ E 2 ν,
      ⟪x,y⟫ = ⟪(record ν hJ).starProjection x, (record ν hJ).starProjection y⟫)
    {X Y : Ω → ℝ} (hx : AEStronglyMeasurable[D] X ν) (hy : AEStronglyMeasurable[E] Y ν)
    (hX : MemLp X 2 ν) (hY : MemLp Y 2 ν) :
    (∫ ω, (X * Y) ω ∂ν) = ∫ ω, (ν[X | J] * ν[Y | J]) ω ∂ν := by
  let x := hX.toLp X
  let y := hY.toLp Y
  have hp := h x (mem_lpMeas_iff_aestronglyMeasurable.mpr (hx.congr hX.coeFn_toLp.symm))
    y (mem_lpMeas_iff_aestronglyMeasurable.mpr (hy.congr hY.coeFn_toLp.symm))
  rw [L2.inner_def,L2.inner_def] at hp
  simp only [Real.inner_apply] at hp
  have hx' : ⇑((record ν hJ).starProjection x) =ᵐ[ν] ν[X | J] :=
    (represents hJ x).trans (condExp_congr_ae hX.coeFn_toLp)
  have hy' : ⇑((record ν hJ).starProjection y) =ᵐ[ν] ν[Y | J] :=
    (represents hJ y).trans (condExp_congr_ae hY.coeFn_toLp)
  exact (integral_congr_ae (hX.coeFn_toLp.mul hY.coeFn_toLp).symm).trans
    (hp.trans (integral_congr_ae (hx'.mul hy')))

private theorem from_pair (hJ : J ≤ m)
    (hl : lpMeas ℝ ℝ J 2 ν ≤ lpMeas ℝ ℝ D 2 ν ⊓ lpMeas ℝ ℝ E 2 ν)
    (hp : ∀ x ∈ lpMeas ℝ ℝ D 2 ν, ∀ y ∈ lpMeas ℝ ℝ E 2 ν,
      ⟪x,y⟫ = ⟪(record ν hJ).starProjection x, (record ν hJ).starProjection y⟫) :
    Markov ν D E J := by
  have hs {X : Ω → ℝ} (hX : MemLp X 2 ν) (hx : AEStronglyMeasurable[J] X ν) :
      AEStronglyMeasurable[D] X ν ∧ AEStronglyMeasurable[E] X ν := by
    have h := hl (mem_lpMeas_iff_aestronglyMeasurable.mpr
      (hx.congr hX.coeFn_toLp.symm) : hX.toLp X ∈ lpMeas ℝ ℝ J 2 ν)
    exact ⟨(mem_lpMeas_iff_aestronglyMeasurable.mp h.1).congr hX.coeFn_toLp,
      (mem_lpMeas_iff_aestronglyMeasurable.mp h.2).congr hX.coeFn_toLp⟩
  have hf (X Y : Ω → ℝ) (hx : AEStronglyMeasurable[D] X ν) (hy : AEStronglyMeasurable[E] Y ν)
      (hX : MemLp X 2 ν) (hY : MemLp Y 2 ν) :
      ν[X * Y | J] =ᵐ[ν] ν[X | J] * ν[Y | J] := by
    have hi : Integrable (ν[X | J] * ν[Y | J]) ν :=
      (hX.condExp one_le_two).integrable_mul (hY.condExp one_le_two)
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hJ (hX.integrable_mul hY)
      (fun _ _ _ => hi.integrableOn) ?_
      (stronglyMeasurable_condExp.mul stronglyMeasurable_condExp).aestronglyMeasurable
    intro A hA _
    have hA' := hJ A hA
    have h₁ := (hs ((memLp_const (μ := ν) (p := 2) (1:ℝ)).indicator hA'.nullMeasurableSet)
      (stronglyMeasurable_const.indicator hA).aestronglyMeasurable).1
    have hx' : AEStronglyMeasurable[D] (A.indicator X) ν := by
      refine (h₁.mul hx).congr (.of_forall fun ω => ?_)
      by_cases hw : ω ∈ A <;> simp [hw]
    rw [← integral_indicator hA',← integral_indicator hA']
    refine Eq.trans ?_ ((record_pair hJ hp hx' hy (hX.indicator hA'.nullMeasurableSet) hY).symm.trans ?_)
    · refine integral_congr_ae ?_
      filter_upwards [condExp_indicator (hX.integrable one_le_two) hA] with ω hw
      by_cases hω : ω ∈ A <;> simp [hw,hω]
    · refine integral_congr_ae (.of_forall fun ω => ?_)
      by_cases hω : ω ∈ A <;> simp [hω]
  exact ⟨hJ,hf,fun X hX => ⟨hs hX, fun h => common hJ hX (hf X X h.1 h.2 hX hX)⟩⟩

end Factor

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {a z : ℕ → Spacing}
    (r : Realization ρ b μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))


include r in
theorem markov_of_plane (hS : IsRawField S) (h : Reheat.Realization S b a z μ)
    (hface : Transports ρ b μ π G (fun _ => face) zeroRecord) :
    Markov μ.toMeasure (info future) (info past) zeroRecord := by
  refine from_pair zeroRecord_le (Surface.Plane.Arm.supported hS ⟨b,a,z,h⟩) ?_
  intro x hx y hy
  obtain ⟨u,hu,ht⟩ := side_reached r (D := future) (upper 0 0)
    (fun _ hf n => Recovery.Plane.Sample.upper hS (fun _ => z n) (a n) hf) hx
  obtain ⟨v,hv,hs⟩ := side_reached r (D := past) (lower 0 0)
    (fun _ hf n => Recovery.Plane.Sample.lower hS (fun _ => z n) (a n) hf) hy
  have h₃ := germ_limit (J := ⟨zeroRecord,zeroRecord_le⟩) r hface ht
  have h₄ := germ_limit (J := ⟨zeroRecord,zeroRecord_le⟩) r hface hs
  have h₁ := ht.inner (𝕜 := ℝ) hs
  have h₂ := h₃.inner (𝕜 := ℝ) h₄
  rw [(embed r.field).inner_map_map] at h₁ h₂
  refine tendsto_nhds_unique h₁ (h₂.congr fun n => ?_)
  let Q := record ρ (pulled_le (r.mesh n) face_le)
  change ⟪Q.starProjection (u n), Q.starProjection (v n)⟫ = ⟪u n,v n⟫
  rw [← inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr (Q.starProjection_apply_mem _)]
  change ⟪(record ρ (pulled_le (r.mesh n) face_le)).starProjection (u n),v n⟫ = _
  rw [← sampled_markov (r.mesh n) (hu n),inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr (hv n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening
end
