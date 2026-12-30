module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Match

/-! Choose finite digits in the prescribed rectangle to recover every clipped thermal trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Collision (grid cell rounded rounded_dist measurable_grid measurable_rounded tendsto_rounded)
open Critical.Drop (axial)
open Length.Return (Active)
open Equator.Rigid.Special.Axis.Margin (pinPoint)
open Equator.Rigid.Special.Axis.Reading (event)
open scoped Topology ContDiff

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}
    {a z : ℕ → Spacing} {u : ℕ → Length.Band}
open Critical.Rotation (Plane)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin (slabTest slabTest_compact slabTime pinTime)
open Recovery.Plane (space)
open Equator.Loop.Time
open Equator.Plane (place)
open StatisticalMechanics UniqueCFT.Entropy

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {M : MomentFamily 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {ψ : Plane → ℝ}

theorem local_approximation (r : Surface.Realization ρ u Q π G (fun j => Recovery.Strong.Mesh.field S (fun _ => z j) (a j)))
    (h : Reheat.Realization S u a z Q) (hS : IsRawField S)
    (hG : Growth η c C) (hη : 0 < η) (hc₀ : 0 < c) (hC : 0 < C) (hm : RepresentsMoments Q M)
    (i : Fin (2 : ℕ+)) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {Y : space Q} (hY : Tendsto (fun m => Margin.Color.fieldLeg hm i (slabTest m hψ hc)) atTop (𝓝 Y.val))
    {X : Field 2 → ℝ} (hX : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ))
    {t : ℕ → ℝ} (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {d e : ℂ} (hs : Transfer.planeComplex '' tsupport ψ ⊆ Light.Plane.rectangle d e) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∃ (A : Finset Sweep.Site) (W : SpinConfiguration 2 → ℝ),
        Measurable W ∧ (∀ x ∈ A, Light.Plane.samplePoint t n x ∈ Light.Plane.rectangle d e) ∧
        DependsOn W (place '' (A : Set Sweep.Site)) ∧
        Integrable (fun ξ => (W (π n ξ) - X (G ξ)) ^ 2) ρ ∧
        (∫ ξ, (W (π n ξ) - X (G ξ)) ^ 2 ∂ρ) ≤ ε := by
  intro ε hε
  obtain ⟨m,hm'⟩ := (sample_cost r h hS hG hη hc₀ hC hm i hψ hc hY hX hε).exists
  filter_upwards [hm'] with n hn
  obtain ⟨A,⟨u,v,hsub,hA⟩,hdep⟩ :=
    Transfer.slab_sample_inRect (V := pure (n,0,0)) hS (fun _ => z n) he
      (Set.Subset.refl _) hψ hc (Set.Subset.refl _) hs m
  rw [Ultrafilter.coe_pure,eventually_pure] at hA
  refine ⟨A n,_,Margin.Color.measurable_sample hS _ _ _ _ _,fun x hx => hsub (hA x hx),?_,hn⟩
  intro σ τ hστ
  rw [← Margin.Color.sample_rotate hS,← Margin.Color.sample_rotate hS]
  exact hdep n fun j hj => Subtype.ext
    (congrArg (fun s : Spin 2 => (Margin.Color.frame i).symm s.val) (hστ j hj))

open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Equator.Rigid.Special.Axis.Probe (Fits fitted_digit)

theorem digit [IsProbabilityMeasure ρ] (r : Surface.Realization ρ u Q π G (fun j => Recovery.Strong.Mesh.field S (fun _ => z j) (a j)))
    (h : Reheat.Realization S u a z Q) (hS : IsRawField S)
    (hG : Growth η c C) (hη : 0 < η) (hc₀ : 0 < c) (hC : 0 < C) (hm : RepresentsMoments Q M)
    (i : Fin (2 : ℕ+)) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {Y : space Q} (hY : Tendsto (fun m => Margin.Color.fieldLeg hm i (slabTest m hψ hc)) atTop (𝓝 Y.val))
    {X : Field 2 → ℝ} (hX : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ))
    {t : ℕ → ℝ} (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {d e : ℂ} (hs : Transfer.planeComplex '' tsupport ψ ⊆ Light.Plane.rectangle d e)
    (hmX : Measurable[zeroRecord] X) {K : ℝ} (hK : 0 < K) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      ∃ b, Fits t (Light.Plane.rectangle d e) n b ∧ (∫ ξ,
        (b.value (π n ξ) - (Probe.box K ∘ X) (G ξ))^2 ∂ρ) ≤ ε := by
  intro ε hε
  filter_upwards [local_approximation r h hS hG hη hc₀ hC hm i hψ hc hY hX he hs _
    (show 0 < ε/9*K^2 by positivity)] with n hn
  obtain ⟨A,W,hW,hrect,hdep,hi,hcost⟩ := hn
  exact fitted_digit (r.mesh n) ((hmX.mono zeroRecord_le le_rfl).comp r.field.measurable)
    hW hrect hdep hK hε hi hcost

theorem available [IsProbabilityMeasure ρ]
    (r : Surface.Realization ρ u Q π G (fun j => Recovery.Strong.Mesh.field S (fun _ => z j) (a j)))
    (hS : IsRawField S) (h : Reheat.Realization S u a z Q)
    (hG : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    {t : ℕ → ℝ} (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {hm : RepresentsMoments Q M} (T : Probe.Traces hm) :
    Surface.Plane.Available ρ π G t T := by
  intro k
  let b := k.letter
  exact digit r h hS hG hη hc hC hm b.color
    (Transfer.chartSmooth b.level b.point.2) (Transfer.chartCompact b.level b.point.2)
    (T.limit b.color b.level b.point.2) (T.real b.color b.level b.point.2)
    he k.chart (T.measurable b.color b.level b.point.2) k.pos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab
end
