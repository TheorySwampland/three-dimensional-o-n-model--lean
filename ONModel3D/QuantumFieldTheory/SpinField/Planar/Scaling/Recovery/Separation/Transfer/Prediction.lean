module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Transfer.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Information
import Mathlib.Tactic.Linarith

/-! Transfer each exponential prediction to a common probability
space and combine the cell information over the disjoint cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Transfer

open MeasureTheory Critical NonGaussian Scaling Filter QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {W X : Set (Point 2)} {f k : SpinTest 2}

open Strong.Magnetic (info)
open Strong.Mesh (field)
variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}

theorem rectangular (c : Point 2) {r : ℝ} (hr : 0 < r) :
    Block.Unit.Rectangular (Metric.ball c r) := by
  refine ⟨fun i => c i - r,fun i => c i + r,fun i => by linarith only [hr],Or.inl ?_⟩
  ext x
  rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff hr]
  change (∀ i, ‖(x - c) i‖ < r) ↔ ∀ i, c i - r < x i ∧ x i < c i + r
  refine forall_congr' fun i => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem prediction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    (hX : Patch W X) (hf : HasCompactSupport ⇑f) :
    Square ρ (fun n =>
      (ν.toMeasure[(fun σ => Real.exp (field S z (a n) σ f)) |
        Cell.information (location (a n) ⁻¹' X)]) ∘ π n)
      ((μ.toMeasure[(fun ω : Field 2 => Real.exp (ω f)) | info X]) ∘ G) := by
  obtain ⟨hf',hx,ht'⟩ := Block.Union.Exponential.strong hν hS ha h hμ hp hl hG hg ht f hf
  refine ⟨(hf'.condExp one_le_two).comp_measurePreserving ⟨hG,hg⟩,
    fun n => ((hx n).condExp one_le_two).comp_measurePreserving ⟨hp n,hl n⟩,?_⟩
  obtain ⟨I,_,D,hD,he,rfl⟩ := hX.shape
  let := Fintype.ofFinite I
  have hd (i : I) : Block.Unit.Rectangular (D i) := by
    obtain ⟨c,r,hr,hd⟩ := hD i
    rw [hd]
    exact rectangular c hr
  have hh := Block.Union.strong hν hS ha h hμ hd he hp hl hG hg ht hf' hx ht'
  simpa only [Function.comp_apply,Block.Union.information,← Set.preimage_iUnion] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Transfer
end
