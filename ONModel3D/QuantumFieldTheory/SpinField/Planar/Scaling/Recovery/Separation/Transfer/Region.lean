module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Transfer.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Fill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Exponential.Moment

/-! Pass the conditional covariance of two exponential readings
from finite patches to the full magnetic information in an open set. -/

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

theorem memLp (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hf : HasCompactSupport ⇑f) :
    MemLp (fun ω : Field 2 => Real.exp (ω f)) 2 μ.toMeasure := by
  obtain ⟨C,_,hc⟩ := exponential_uniform hν hS ha h hμ f hf (p := 4) (by norm_num)
  have hi := (Block.Union.Exponential.limit hS h f (C := C) (hc.mono fun _ hn => hn.2)).1
  exact Block.Union.Exponential.memLp (continuous_eval_const f).measurable hi

theorem pair (f k : SpinTest 2) :
    (fun ω : Field 2 => Real.exp (ω (f + k))) =
      (fun ω : Field 2 => Real.exp (ω f)) * (fun ω : Field 2 => Real.exp (ω k)) := by
  ext ω
  rw [Pi.mul_apply,map_add,Real.exp_add]

theorem fill (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hW : IsOpen W) (hX : Patch W X) (hf : HasCompactSupport ⇑f) (hk : HasCompactSupport ⇑k) :
    ∃ D : ℕ → Set (Point 2), (∀ n, Patch W (D n)) ∧ (∀ n, X ⊆ D n) ∧
      Tendsto (fun n => error μ.toMeasure (info (D n))
        (fun ω : Field 2 => Real.exp (ω f)) (fun ω : Field 2 => Real.exp (ω k))) atTop
        (𝓝 (error μ.toMeasure (info W)
          (fun ω : Field 2 => Real.exp (ω f)) (fun ω : Field 2 => Real.exp (ω k)))) := by
  obtain ⟨D,hd,hi,ht⟩ := Fill.exhaust hν hS ha h hμ hW hX
  have hp {F : Field 2 → ℝ} (hF : MemLp F 2 μ.toMeasure) :
      Square μ.toMeasure (fun n => μ.toMeasure[F | info (D n)]) (μ.toMeasure[F | info W]) := by
    refine ⟨hF.condExp one_le_two,fun _ => hF.condExp one_le_two,?_⟩
    refine (ht F hF).congr' (.of_forall fun _ => ?_)
    exact integral_congr_ae (.of_forall fun _ => sub_sq_comm _ _)
  have hf' := memLp hν hS ha h hμ hf
  have hk' := memLp hν hS ha h hμ hk
  have hfk : HasCompactSupport ⇑(f + k) := hf.add hk
  have hp' := memLp hν hS ha h hμ hfk
  rw [pair] at hp'
  exact ⟨D,hd,hi,tendsto_cost (hp hf') (hp hk') (hp hp')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Transfer
end
