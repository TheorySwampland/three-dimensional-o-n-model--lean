module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Color
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Choose

/-! The truncated sharp-time reading of either magnetic component is the
action of a self-adjoint operator in the algebra of the rectangle that
contains the support of the test. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice

open Critical Collision Filter MeasureTheory NonGaussian Margin
open Critical.Rotation (Plane)
open Recovery.Plane (Realization space)
open Recovery.Plane.Embedding (j)
open Equator.Loop.Time
open Light.Plane (rectangle localNet)
open Probe (trim trim_eq box_continuous box_bound Fits fitted_digit local_multiplier)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open scoped ContDiff Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

theorem colored {M : MomentFamily 2} (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hm : RepresentsMoments Q M) (i : Fin (2 : ℕ+)) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) {Y : space Q}
    (hY : Tendsto (fun k => Color.fieldLeg hm i (slabTest k hψ hψc)) atTop (𝓝 Y.val))
    {X : Field 2 → ℝ} (hX : Measurable[zeroRecord] X)
    (hx : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ)) {c : ℝ} (hc : 0 < c) {d e : ℂ}
    (hs : Transfer.planeComplex '' tsupport ψ ⊆ rectangle d e) :
    ∃ B ∈ localNet hν hv (ht.mono_left hu) (rectangle d e), IsSelfAdjoint B ∧
      ∀ x, B (j r hν hS ha hl hn hu hv ht he x) =
        j r hν hS ha hl hn hu hv ht he ((trim Q hX hc).multiplier x) := by
  have hb : ∀ w, |(Probe.box c ∘ X) w| ≤ 1 := fun w => box_bound hc (X w)
  have hfit : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∃ b, Fits t (rectangle d e) n b ∧
      (∫ ξ, (b.value (π n ξ) - (Probe.box c ∘ X) (G ξ))^2 ∂ρ) ≤ ε := by
    intro ε hε
    have hl' := Color.slab_local r hν hS hp ha hl hQ hm i hψ hψc hY hx he hs (ε/9*c^2) (by positivity)
    filter_upwards [hl'] with n hn'
    obtain ⟨A,W,hW,hA,hdep,hi,hle⟩ := hn'
    exact fitted_digit (r.mesh n) ((hX.mono zeroRecord_le le_rfl).comp r.field.measurable) hW hA hdep
      hc hε hi hle
  obtain ⟨B,hB,hsa,hact⟩ := local_multiplier r hν hS ha hl hn hu hv ht he
    ((box_continuous c).measurable.comp hX) hb hfit
  refine ⟨(c:ℂ) • B,(localNet hν hv (ht.mono_left hu) _).toStarSubalgebra.smul_mem hB _,?_,fun x => ?_⟩
  · rw [IsSelfAdjoint,star_smul,hsa.star_eq]
    simp
  · rw [smul_apply,hact,trim_eq,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice
end
