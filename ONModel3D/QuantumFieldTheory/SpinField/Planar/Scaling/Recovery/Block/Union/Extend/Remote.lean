module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Setting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Coupling.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior

/-! Fixed finite exterior records converge on the coupling. Their
projected realizations converge by cylinder approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Extend

open Critical MeasureTheory Filter QFTInfra.Foundation
open Strong.Magnetic (info info_le)
open Strong.Exterior (Cylinder)
open Cell (read Row)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
variable {s : Setting ρ} {X Y : Field 2 → ℝ} {b c : ℕ → Cut} {j : ℕ}
open Strong.Extension (affine affine_memLp affine_limit affine_projection)
open Strong.Coupling (row_memLp)

theorem record_limit (s : Setting ρ) {D : Set (Point 2)} (hb : Block.Generates D s.μ b)
    (j : ℕ) (u : Row j → ℝ) :
    Match ρ (fun n ξ => u (read b j (s.F n (s.π n ξ))))
      (fun ξ => u (read b j (s.G ξ))) :=
  Union.Coupling.row_of_tests (F := fun n => s.F n ∘ s.π n)
    (fun n => (s.measured n).comp (s.law n).measurable)
    s.limit.measurable s.limit.map_eq hb (fun i => s.tests (b i).test) j u

theorem Remote.row (h : Remote s) (hc : Block.Generates (closure s.U)ᶜ s.μ c)
    (j : ℕ) (u : Row j → ℝ) : Known s (fun ω => u (read c j ω)) := by
  have h₁ (n) := row_memLp s.ν.toMeasure c j u (s.measured n)
  have h₂ := row_memLp s.μ.toMeasure c j u
    (show Measurable (fun ω : Field 2 => ω) from measurable_id)
  have h₃ := record_limit s hc j u
  refine ⟨h₁,h₂,h₃,extend h₂ h₁ h₃ ?_⟩
  intro ε he
  have hm := (measurable_of_finite u).comp (local_read hc j)
  obtain ⟨t,_,Y,hY,hy,herr⟩ := Strong.Exterior.dense_unit s.μ hm h₂ he
  have hv (n) := hY.memLp_comp s.ν.toMeasure (s.measured n)
  have hw := hY.memLp s.μ.toMeasure
  have ht := hY.converges (F := fun n => s.F n ∘ s.π n)
    (fun n => (s.measured n).comp (s.law n).measurable) s.limit.measurable s.tests
  refine ⟨affine t Y, ⟨fun n => affine_memLp t (hv n), affine_memLp t hw, ?_, ?_⟩, herr⟩
  · exact affine_limit t (f := fun n ξ => Y (s.F n (s.π n ξ))) (g := Y ∘ s.G) ht
  exact affine_projection (W := fun n => Y ∘ s.F n) s.law s.limit s.bounded
    (info_le s.U) hv hw t (h Y hY hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Extend
end
