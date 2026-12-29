module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Color

/-! The clipped local slab operator exists for either spin component. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Collision Filter MeasureTheory NonGaussian Margin
open Critical.Rotation (Plane)
open Recovery.Plane (Realization space)
open Recovery.Plane.Embedding (j)
open Equator.Loop.Time
open Light.Plane (rectangle localNet)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open scoped ContDiff Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2} {M : MomentFamily 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {S : LatticeFamily}
    {p : RealTest} {a : ℕ → Spacing} {X : Field 2 → ℝ} {c q : ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index} {t : ℕ → ℝ}

theorem clipped_slab_color
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hm : RepresentsMoments Q M) (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ y > (0:ℝ), line Q y ≤ line Q 1 * y ^ (-q))
    (i : Fin (2 : ℕ+)) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {Y : space Q} (hY : Tendsto (fun k => Color.fieldLeg hm i (slabTest k hψ hψc)) atTop (𝓝 Y.val))
    (hX : Measurable[zeroRecord] X) (hx : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ))
    (hc : 0 < c) {d e : ℂ} (hs : Transfer.planeComplex '' tsupport ψ ⊆ rectangle d e) :
    ∃ B ∈ localNet hν hv (ht.mono_left hu) (rectangle d e), IsSelfAdjoint B ∧
      ∀ x, B (j r hν hS ha hl hn hu hv ht he x) =
        j r hν hS ha hl hn hu hv ht he ((trim Q hX hc).multiplier x) := by
  have hb : ∀ w, |(box c ∘ X) w| ≤ 1 := fun w => box_bound hc (X w)
  have hfit : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∃ b, Fits t (rectangle d e) n b ∧ (∫ ξ,
        (b.value (π n ξ) - (box c ∘ X) (G ξ))^2 ∂ρ) ≤ ε := by
    intro ε hε
    filter_upwards [Color.slab_local r hν hS hp ha hl hQ hm hq h₂ hy hd i hψ hψc hY hx he hs _
      (show 0 < ε/9*c^2 by positivity)] with n hn'
    obtain ⟨A,W,hW,hrect,hdep,hi,hcost⟩ := hn'
    exact fitted_digit (r.mesh n) ((hX.mono zeroRecord_le le_rfl).comp r.field.measurable)
      hW hrect hdep hc hε hi hcost
  obtain ⟨B,hB,hsa,hact⟩ := local_multiplier r hν hS ha hl hn hu hv ht he
    ((box_continuous c).measurable.comp hX) hb hfit
  refine ⟨(c:ℂ) • B,(localNet hν hv (ht.mono_left hu) _).toStarSubalgebra.smul_mem hB _,?_,?_⟩
  · rw [IsSelfAdjoint,star_smul,hsa.star_eq]
    simp
  · intro x
    rw [smul_apply,hact,trim_eq,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
