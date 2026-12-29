module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Dense

/-! A real magnetic insertion as a field observable in the normalized law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Critical Filter MeasureTheory
open Equator.Rigid (normalizedLaw)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (raw placed_range placed_total)
open Letter.Packet.Field.Radial (System Ambient interior)

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ) {ψ : RealTest} {r : Spacing}

/-- The field evaluated against a real test in one magnetic component. -/
def leg (i : Fin 2) (ψ : RealTest) : Ambient Q :=
  raw s.regular.products (⟨1,fun _ => i,fun _ => ψ⟩ : Block)

theorem leg_ae (i : Fin 2) (ψ : RealTest) :
    leg s i ψ =ᵐ[(normalizedLaw Q).toMeasure] fun ω => ω (componentTest i ψ) := by
  filter_upwards [Stress.Shear.Net.Law.product_ae s.regular.products
    (fun _ : Fin 1 => componentTest i ψ)] with ω hω
  change leg s i ψ ω = ∏ _ : Fin 1, ω (componentTest i ψ) at hω
  simpa only [Fin.prod_univ_one] using hω

theorem leg_interior (i : Fin 2) (hψ : HasCompactSupport ⇑ψ) (h₀ : 0 ∉ tsupport ⇑ψ)
    (hr : ∀ x ∈ tsupport ⇑ψ, Critical.Interaction.radius x < r.val) :
    leg s i ψ ∈ interior Q 0 r := by
  change leg s i ψ ∈ Stress.Shear.Net.localSpace (normalizedLaw Q) 0 r.val
  rw [placed_total s.regular s.moments Δ,placed_range]
  apply Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
  refine ⟨1,fun _ => i,fun _ => ψ,fun _ => ⟨hψ,h₀,?_⟩,?_⟩
  · simpa only [sub_zero] using hr
  filter_upwards [leg_ae s i ψ] with ω hω
  simpa only [Fin.prod_univ_one] using hω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
