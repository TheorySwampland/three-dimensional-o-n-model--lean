module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Precise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Rebase.Reader

/-! After rescaling the law, the signal and the selected vector are pulled back by the same map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical Topology

namespace Signal

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {n m : ℕ} {t D V τ z b b₀ b₁ H : ℝ} {μ : FieldLaw 2}
    {ψ : RealTest} {f : I → RealTest} {g : J → RealTest} {U : Reader (A × Tag.Bits)}


open Selection.Letter.Packet.Field (rebase)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)

theorem rebase_precise {c : Spacing} {Q : FieldLaw 2} (hg : 0 < gain Q)
    (h : ∀ᶠ P : FieldLaw 2 in 𝓝 (Q.map fun ω => c.val • ω),
      Response.Block.Precise P ψ f g m z t D U b₀ b₁ V τ) :
    ∀ᶠ P : FieldLaw 2 in 𝓝 (normalizedLaw Q),
      Response.Block.Precise P ψ f g m z t D (rebase Q c U) b₀ b₁ V τ := by
  let T := fun ω : Field 2 => (c.val/gain Q) • ω
  have ht : Continuous T := continuous_const_smul _
  have he : (normalizedLaw Q).map T = Q.map fun ω => c.val • ω := by
    apply Subtype.ext
    exact (Selection.Letter.Packet.Field.Radial.normed_preserves c hg).map_eq
  have hl : Tendsto (fun P : FieldLaw 2 => P.map T) (𝓝 (normalizedLaw Q))
      (𝓝 (Q.map fun ω => c.val • ω)) := he ▸ (ProbabilityMeasure.continuous_map ht).tendsto _
  filter_upwards [hl.eventually h] with P hP
  obtain ⟨b,hb,Z,hm,hp,hp',hv,hv',ha,ha',hx,hx'⟩ := hP
  have hc {u : Field 2 → ℝ} {B : ℝ} (hu : Integrable u (P.map T).toMeasure)
      (hi : (∫ ω, u ω ∂(P.map T).toMeasure) ≤ B) :
      Integrable (u ∘ T) P.toMeasure ∧ (∫ ω, u (T ω) ∂P.toMeasure) ≤ B := by
    rw [ProbabilityMeasure.toMeasure_map] at hu hi
    exact ⟨hu.comp_measurable ht.measurable,
      (integral_map ht.measurable.aemeasurable hu.aestronglyMeasurable).symm.trans_le hi⟩
  exact ⟨b,hb,Z ∘ T,hm.comp ht.measurable,(hc hp hp').1,(hc hp hp').2,(hc hv hv').1,
    (hc hv hv').2,(hc ha ha').1,(hc ha ha').2,hc hx hx'⟩

end Signal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
