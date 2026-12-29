module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Transfer.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Transfer.Region

/-! The mean absolute conditional covariance of two exponential
readings given a finite cube patch converges along the coupled
lattice approximation. -/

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

theorem mesh_pair (S : LatticeFamily) (z : Spacing → Spacing) (t : Spacing) (f k : SpinTest 2) :
    (fun σ => Real.exp (field S z t σ (f + k))) =
      (fun σ => Real.exp (field S z t σ f)) * (fun σ => Real.exp (field S z t σ k)) := by
  ext σ
  rw [Pi.mul_apply,map_add,Real.exp_add]

theorem tendsto_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    (hX : Patch W X) (hf : HasCompactSupport ⇑f) (hk : HasCompactSupport ⇑k) :
    Tendsto (fun i => error ν.toMeasure (Cell.information (location (a i) ⁻¹' X))
      (fun σ => Real.exp (field S z (a i) σ f)) (fun σ => Real.exp (field S z (a i) σ k)))
      atTop (𝓝 (error μ.toMeasure (info X)
        (fun ω : Field 2 => Real.exp (ω f)) (fun ω : Field 2 => Real.exp (ω k)))) := by
  have hr := prediction hν hS ha h hμ hp hl hG hg ht hX
    (show HasCompactSupport ⇑(f + k) from hf.add hk)
  simp only [pair,mesh_pair] at hr
  have hp' := prediction hν hS ha h hμ hp hl hG hg ht hX hf
  have hq' := prediction hν hS ha h hμ hp hl hG hg ht hX hk
  have hρ : MeasurePreserving G ρ μ.toMeasure := ⟨hG,hg⟩
  rw [← cost_eq hρ (memLp hν hS ha h hμ hf) (memLp hν hS ha h hμ hk)]
  refine (tendsto_cost hp' hq' hr).congr' (.of_forall fun n => ?_)
  have hn : MeasurePreserving (π n) ρ ν.toMeasure := ⟨hp n,hl n⟩
  exact cost_eq hn (Block.Union.Exponential.lattice hS ν z (a n) f)
    (Block.Union.Exponential.lattice hS ν z (a n) k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Transfer
end
