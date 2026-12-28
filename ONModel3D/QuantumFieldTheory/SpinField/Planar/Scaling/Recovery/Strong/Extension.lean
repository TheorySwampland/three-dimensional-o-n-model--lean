module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Density
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extend the unit-cylinder theorem to square-integrable magnetic readings on the same coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Extension

open Critical Filter MeasureTheory Scaling
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {ν : ProbabilityMeasure Ω}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}

theorem strong (hS : IsRawField S) (hp : ∀ n, Measurable (π n))
    (hl : ∀ n, ρ.map (π n) = ν.toMeasure) (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => Mesh.field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    (hu : ∀ Y, Exterior.Cylinder Exterior.region Y → (∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) →
      Tendsto (fun n => ∫ ξ, (Mesh.physical ν (a n) (Y ∘ Mesh.field S z (a n)) (π n ξ) -
        (μ.toMeasure[Y | Magnetic.info cube]) (G ξ))^2 ∂ρ) atTop (𝓝 0))
    {X : Field 2 → ℝ} (hm : Measurable[Magnetic.info Exterior.region] X)
    (hX : MemLp X 2 μ.toMeasure) {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n, MemLp (Z n) 2 ν.toMeasure)
    (hx : Tendsto (fun n => ∫ ξ, (Z n (π n ξ) - X (G ξ))^2 ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ, (Mesh.physical ν (a n) (Z n) (π n ξ) -
      (μ.toMeasure[X | Magnetic.info cube]) (G ξ))^2 ∂ρ) atTop (𝓝 0) := by
  have hs (n : ℕ) : MeasurePreserving (π n) ρ ν.toMeasure := ⟨hp n, hl n⟩
  have hG' : MeasurePreserving G ρ μ.toMeasure := ⟨hG, hg⟩
  let F (n : ℕ) := Mesh.field S z (a n)
  have hF (n : ℕ) : Measurable (F n) := (lattice_scaled hS z (a n)).1
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hd : 0 < ε / 33 := by positivity
  obtain ⟨c, _, Y, hY, hy, hxy⟩ := Exterior.dense_unit μ hm hX hd
  let W (n : ℕ) := Y ∘ F n
  have hw (n : ℕ) : MemLp (W n) 2 ν.toMeasure :=
    MemLp.of_bound (hY.continuous.measurable.comp (hF n)).aestronglyMeasurable 1
      (ae_of_all _ fun σ => (Real.norm_of_nonneg (hy (F n σ)).1).trans_le (hy (F n σ)).2)
  have hY' := hY.memLp μ.toMeasure
  have h₁ := affine_limit c (f := fun n => W n ∘ π n) (g := Y ∘ G)
    (hY.converges (F := fun n => F n ∘ π n) (fun n => (hF n).comp (hp n)) hG ht)
  have h₂ := affine_projection hs hG' (fun n => Cell.information_le (Mesh.sites (a n)))
    (Magnetic.info_le cube) hw hY' c (hu Y hY hy)
  filter_upwards [hx.eventually_lt_const hd, h₁.eventually_lt_const hd,
    h₂.eventually_lt_const hd] with n h₃ h₄ h₅
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact (Extension.compare (hs n) hG' (Cell.information (Mesh.sites (a n)))
    (Magnetic.info cube) (hZ n) (affine_memLp c (hw n)) hX (affine_memLp c hY')
    h₃ hxy h₄ h₅).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Extension
end
