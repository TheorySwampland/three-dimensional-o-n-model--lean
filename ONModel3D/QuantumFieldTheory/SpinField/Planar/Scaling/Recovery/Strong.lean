module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result

/-! Strong convergence of the physical cube projections along any vanishing
mesh with a nonzero weak limit. All comparisons take place on the given
coupling of the spins and the limiting field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong

open Critical Filter MeasureTheory Scaling NonGaussian
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {ν : ProbabilityMeasure Ω}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => Mesh.field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))

include hν hS ha h hμ hp hl hG hg ht

/-- The lattice data may be arbitrary square-integrable approximants
of an exterior magnetic observation on the coupling. -/
theorem projection {X : Field 2 → ℝ} (hm : Measurable[Magnetic.info Exterior.region] X)
    (hX : MemLp X 2 μ.toMeasure) {Z : ℕ → Ω → ℝ} (hZ : ∀ n, MemLp (Z n) 2 ν.toMeasure)
    (hx : Tendsto (fun n => ∫ ξ, (Z n (π n ξ) - X (G ξ))^2 ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ, (Mesh.physical ν (a n) (Z n) (π n ξ) -
      (μ.toMeasure[X | Magnetic.info cube]) (G ξ))^2 ∂ρ) atTop (𝓝 0) :=
  Extension.strong hS hp hl hG hg ht
    (cylinder hν hS (Recovery.Layer.threeStep (Equator.Window.Ramp.Shell.nine_free hν))
      ha h hμ hp hl hG hg ht) hm hX hZ hx

/-- For bounded continuous cylinders, take the same observation on
each mesh without a separate mean square approximation hypothesis. -/
theorem of_cylinder {X : Field 2 → ℝ} (hX : Exterior.Cylinder Exterior.region X) :
    Tendsto (fun n => ∫ ξ, (Mesh.physical ν (a n) (X ∘ Mesh.field S z (a n)) (π n ξ) -
      (μ.toMeasure[X | Magnetic.info cube]) (G ξ))^2 ∂ρ) atTop (𝓝 0) := by
  have hm n : Measurable (Mesh.field S z (a n)) := (lattice_scaled hS z (a n)).1
  exact projection hν hS ha h hμ hp hl hG hg ht hX.measurable (hX.memLp μ.toMeasure)
    (Z := fun n => X ∘ Mesh.field S z (a n)) (fun n => hX.memLp_comp ν.toMeasure (hm n))
    (hX.converges (F := fun n => Mesh.field S z (a n) ∘ π n)
      (fun n => (hm n).comp (hp n)) hG ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong
