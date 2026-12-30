module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union.Extend.Setting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Coupling.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior

/-! Remote tests on finite magnetic records follow by density of
bounded exterior cylinders and an affine change of range. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union.Extend

open Planar.Recovery
open Recovery.Block.Union.Extend (Match local_read)
open Critical MeasureTheory Filter QFTInfra.Foundation
open Strong.Magnetic (info info_le)
open Strong.Exterior (Cylinder)
open Cell (read Row)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
variable {s : Setting ρ} {X Y : Field 2 → ℝ} {b c : ℕ → Cut} {j : ℕ}
open Strong.Extension (affine affine_memLp affine_limit pull_affine)
open Strong.Coupling (row_memLp)

theorem record_limit (s : Setting ρ) {D : Set (Point 2)} (hb : Recovery.Block.Generates D s.μ b)
    (j : ℕ) (u : Row j → ℝ) :
    Match ρ (fun n ξ => u (read b j (s.F n (s.π n ξ))))
      (fun ξ => u (read b j (s.G ξ))) :=
  Recovery.Block.Union.Coupling.row_of_tests (F := fun n => s.F n ∘ s.π n)
    (fun n => (s.measured n).comp (s.law n).measurable)
    s.limit.measurable s.limit.map_eq hb (fun i => s.tests (b i).test) j u

theorem Remote.row (h : Remote s) (hc : Recovery.Block.Generates (closure s.U)ᶜ s.μ c)
    (j : ℕ) (u : Row j → ℝ) : Known s (fun ω => u (read c j ω)) := by
  have h₁ (n) := row_memLp (s.ν n).toMeasure c j u (s.measured n)
  have h₂ := row_memLp s.μ.toMeasure c j u
    (show Measurable (fun ω : Field 2 => ω) from measurable_id)
  have h₃ := record_limit s hc j u
  refine ⟨h₁,h₂,h₃,extend h₂ h₁ h₃ ?_⟩
  intro ε he
  have hm := (measurable_of_finite u).comp (local_read hc j)
  obtain ⟨t,_,Y,hY,hy,herr⟩ := Strong.Exterior.dense_unit s.μ hm h₂ he
  have hv (n) := hY.memLp_comp (s.ν n).toMeasure (s.measured n)
  have hw := hY.memLp s.μ.toMeasure
  have ht := hY.converges (F := fun n => s.F n ∘ s.π n)
    (fun n => (s.measured n).comp (s.law n).measurable) s.limit.measurable s.tests
  refine ⟨affine t Y, ⟨fun n => affine_memLp t (hv n), affine_memLp t hw, ?_, ?_⟩, herr⟩
  · exact affine_limit t (f := fun n ξ => Y (s.F n (s.π n ξ))) (g := Y ∘ s.G) ht
  refine (affine_limit t
    (f := fun n => ((s.ν n).toMeasure[Y ∘ s.F n | s.m n]) ∘ s.π n)
    (g := (s.μ.toMeasure[Y | info s.U]) ∘ s.G) (h Y hY hy)).congr fun n => ?_
  refine integral_congr_ae ?_
  filter_upwards [pull_affine t (s.law n) (s.bounded n) (hv n),
    pull_affine t s.limit (info_le s.U) hw] with ξ h₁ h₂
  exact congrArg₂ (fun x y : ℝ => (x - y) ^ 2) h₁.symm h₂.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union.Extend
