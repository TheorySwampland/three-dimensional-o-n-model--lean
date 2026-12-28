module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Refresh.Risk
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # Factoring a bounded prediction through two observations

An observation measurable on a joined sigma algebra is the diagonal
of a product-measurable function. Clipping gives a bounded version
on the full product, including pairs absent from the joint law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Refresh

open MeasureTheory

variable {Ω : Type} {A B : MeasurableSpace Ω}

theorem diagonal (A B : MeasurableSpace Ω) :
    (A.prod B).comap (fun x => (x,x)) = A ⊔ B := by
  simpa only [MeasurableSpace.comap_id,id_eq] using
    MeasurableSpace.comap_prodMk (mβ := A) (mγ := B) id id

theorem pair {Y : Ω → ℝ} (hy : Measurable[A ⊔ B] Y) (h : ∀ x, |Y x| ≤ 1) :
    ∃ H : Ω × Ω → ℝ, Measurable[A.prod B] H ∧
      (∀ q, |H q| ≤ 1) ∧ ∀ x, H (x,x) = Y x := by
  rw [← diagonal] at hy
  let : MeasurableSpace (Ω × Ω) := A.prod B
  obtain ⟨H,hH,he⟩ := hy.exists_eq_measurable_comp
  refine ⟨clip ∘ H,measurable_clip.comp hH,fun _ => clip_bound _,fun x => ?_⟩
  change clip ((H ∘ fun x => (x,x)) x) = Y x
  rw [← he,clip_eq (h x)]

theorem observe {H : Ω × Ω → ℝ} (h : Measurable[A.prod B] H) :
    Measurable[A ⊔ B] (fun x => H (x,x)) := by
  rw [← diagonal]
  exact h.comp (Measurable.of_comap_le le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Refresh
end
