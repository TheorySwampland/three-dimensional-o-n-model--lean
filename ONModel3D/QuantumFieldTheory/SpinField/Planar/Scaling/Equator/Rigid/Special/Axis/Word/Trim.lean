module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence.Reading

/-! Truncated magnetic plane tests, including both endpoint actions,
are realized by self-adjoint operators in the actual rectangle algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Collision Filter MeasureTheory NonGaussian Margin
open Critical.Rotation (Plane)
open Recovery.Plane
open Recovery.Plane.Embedding (j)
open Equator.Loop.Time
open Light.Plane (rectangle localNet samplePoint)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open NonGaussian.Charge.Truncation (clip continuous_clip abs_clip)
open scoped ContDiff Topology

variable {X : Field 2 → ℝ} {c : ℝ}

def trim (Q : FieldLaw 2) (hX : Measurable[zeroRecord] X) (hc : 0 < c) :
    Sequence.Reading Q zeroRecord where
  value := clip c ∘ X
  measurable := ((continuous_clip c).measurable.comp hX).aestronglyMeasurable
  bounded := ⟨c,.of_forall fun _ => abs_clip hc.le _⟩

theorem trim_eq (Q : FieldLaw 2) (hX : Measurable[zeroRecord] X) (hc : 0 < c)
    (x : space Q) :
    (trim Q hX hc).multiplier x =
      (c:ℂ) • Sheet.multiplier Q (box c ∘ X) ((box_continuous c).measurable.comp hX)
        (fun w => box_bound hc (X w)) x := by
  let H := box c ∘ X
  have hm : Measurable[zeroRecord] H := (box_continuous c).measurable.comp hX
  have hb : ∀ w, |H w| ≤ 1 := fun w => box_bound hc (X w)
  apply Subtype.ext
  change _ = (c:ℂ) • (Sheet.multiplier Q H hm hb x).val
  rw [Sheet.multiplier_apply]
  let z := Sheet.mul Q.toMeasure H (hm.mono zeroRecord_le le_rfl) hb x.val
  apply Lp.ext
  filter_upwards [(trim Q hX hc).multiplier_apply x,Lp.coeFn_smul (c:ℂ) z,
    Sheet.mul_ae Q.toMeasure H (hm.mono zeroRecord_le le_rfl) hb x.val] with w h₁ h₂ h₃
  change _ = ((c:ℂ) • z) w
  change z w = _ at h₃
  rw [h₁,h₂,Pi.smul_apply,smul_eq_mul,h₃,← mul_assoc,← Complex.ofReal_mul]
  change _ = ((c * (clip c (X w) / c) : ℝ) : ℂ) * x.val w
  rw [mul_div_cancel₀ _ hc.ne']
  rfl

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu hv ht he
local notation "htU" => ht.mono_left hu

theorem clipped_slab {M : MomentFamily 2} {q : ℝ}
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hm : RepresentsMoments Q M) (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ y > (0:ℝ), line Q y ≤ line Q 1 * y ^ (-q))
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {Y : space Q} (hY : Tendsto (fun k => fieldLeg hm (slabTest k hψ hψc)) atTop (𝓝 Y.val))
    (hX : Measurable[zeroRecord] X) (hx : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ))
    (hc : 0 < c) {d e : ℂ} (hs : Transfer.planeComplex '' tsupport ψ ⊆ rectangle d e) :
    ∃ B ∈ localNet hν hv htU (rectangle d e), IsSelfAdjoint B ∧
      ∀ x, B (j₀ x) = j₀ ((trim Q hX hc).multiplier x) := by
  have hb : ∀ w, |(box c ∘ X) w| ≤ 1 := fun w => box_bound hc (X w)
  have hfit : ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      ∃ b, Fits t (rectangle d e) n b ∧ (∫ ξ,
        (b.value (π n ξ) - (box c ∘ X) (G ξ))^2 ∂ρ) ≤ ε := by
    intro ε hε
    obtain ⟨m,hm'⟩ := (slab_sample_cost r hν hS hp ha hl hQ hm hq h₂ hy hd hψ hψc hY hx
      (show 0 < ε/9*c^2 by positivity)).exists
    filter_upwards [hm'] with n hn'
    obtain ⟨A,⟨u,v,hsub,hA⟩,hdep⟩ :=
      Transfer.slab_sample_inRect (V := pure (n,0,0)) hS (probeUnit ν S p) he
        (Set.Subset.refl _) hψ hψc (Set.Subset.refl _) hs m
    rw [Ultrafilter.coe_pure,eventually_pure] at hA
    have hi : ∀ x ∈ A n, samplePoint t n x ∈ rectangle d e :=
      fun x hy => hsub (hA x hy)
    exact fitted_digit (r.mesh n) ((hX.mono zeroRecord_le le_rfl).comp r.field.measurable)
      (Trace.measurable_sample hS _ _ _ _) hi (hdep n) hc hε hn'.1 hn'.2
  obtain ⟨B,hB,hsa,hact⟩ := local_multiplier r hν hS ha hl hn hu hv ht he
    ((box_continuous c).measurable.comp hX) hb hfit
  refine ⟨(c:ℂ) • B,(localNet hν hv htU _).toStarSubalgebra.smul_mem hB _,?_,?_⟩
  · rw [IsSelfAdjoint,star_smul,hsa.star_eq]
    simp
  · intro x
    rw [smul_apply,hact,trim_eq,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
