module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Through

/-! # Reversing the observation fields -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {Ω : Type} {s t mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {K D : Ω × Ω → ℝ} {C ε : ℝ} {n : ℕ}

theorem Represents.mono (h : Represents μ mA mB D)
    (ha : s ≤ mA) (hb : t ≤ mB) : Represents μ s t D :=
  fun F hf => h F (hf.mono (MeasurableSpace.prod_mono ha hb) le_rfl)

variable [IsProbabilityMeasure μ]

theorem Represents.swap (h : Represents μ mA mB D) :
    Represents μ mB mA (D ∘ Prod.swap) := by
  intro F hf hp
  have hs : @Measurable (Ω × Ω) (Ω × Ω) (mA.prod mB) (mB.prod mA) Prod.swap :=
    @measurable_swap Ω Ω mA mB
  exact (h (F ∘ Prod.swap) (hf.comp hs) (fun q => hp q.swap)).trans
    (integral_prod_swap (fun q => D q * F q.swap)).symm

variable [TopologicalSpace Ω] {P Q : Ω × Ω → ℝ}

theorem Channel.swap (h : Channel μ P C) : Channel μ (P ∘ Prod.swap) C := by
  refine ⟨h.continuous.comp continuous_swap,fun q => h.nonneg q.swap,h.column,h.row,?_⟩
  exact ⟨h.moment.1.swap,(integral_prod_swap (fun q => P q ^ (3/2:ℝ))).trans_le h.moment.2⟩

theorem Through.swap (h : Through μ mA mB C) : Through μ mB mA C := by
  obtain ⟨P,Q,hp,hq,hr⟩ := h
  refine ⟨Q,P,hq,hp,?_⟩
  have hsw : mixture μ Q P = mixture μ P Q ∘ Prod.swap := by
    funext q
    exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)
  rw [hsw]
  exact hr.swap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
