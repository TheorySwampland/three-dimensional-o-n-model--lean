module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Normalize

/-! The normalization for every quantum block is precisely the
probability of the two measured rings in the original law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open MeasureTheory Matrix
open Recovery.Block.Variation (cell cells measurable_cell)
open Label (tag labels)
open Redraw (flag)

variable {Ω X Y U V Z I J : Type} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [Fintype U] [Fintype V] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass U] [MeasurableSingletonClass V]
    [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V]
    [Fintype I] [Fintype J] [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure Ω} [IsFiniteMeasure μ] {q : Ω → (X × U) × (Y × V)} {z : Ω → Z}
    {P : Matrix ((X × U) × (Y × V)) Z ℝ}
    (a : X × U → I) (b : Y × V → J)

theorem label_mass (hq : Measurable q) (hz : Measurable z)
    (hP : ∀ x k, μ.real (cell q x ∩ cell z k) = P x k) (w : U × V) :
    (∑ k, ∑ i : I × J, labels a b P ((i.1,w.1),(i.2,w.2)) k) = μ.real (cell (ring q) w) := by
  have hs (x : Ω) : ∑ i, signal q a b i x = 1 := by
    simp [signal, flag, Fintype.sum_prod_type, mul_ite]
  have hm (k : Z) : cell (fun y => (ring q y,z y)) (w,k) = cell z k ∩ cell (ring q) w := by
    ext x
    simp only [cell, Set.mem_ofPred_eq, Set.mem_inter_iff, Prod.mk.injEq, and_comm]
  have he := cells (μ := μ.restrict (cell (ring q) w)) hz (integrable_const (1:ℝ))
  rw [setIntegral_const, smul_eq_mul, mul_one] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [← signal_integral a b hq hP w k]
  rw [hm, Measure.restrict_restrict (measurable_cell hz k),
    ← integral_finsetSum _ (fun i _ =>
      ((mem_signal (μ := μ) a b hq i).integrable one_le_two).integrableOn)]
  simp only [hs]

theorem normalized_gram [Nonempty I] [Nonempty J] (hq : Measurable q) (hz : Measurable z)
    (hP : ∀ x k, μ.real (cell q x ∩ cell z k) = P x k) :
    ∃ H : U × V → Matrix (I × J) (I × J) ℝ,
      (∀ w, (H w).PosSemidef) ∧ (∀ w, (H w).trace = 1) ∧
      ∀ w, Channel.labelGram (labels a b P) w = μ.real (cell (ring q) w) • H w := by
  have hp (x k) : 0 ≤ P x k := (hP x k) ▸ measureReal_nonneg
  obtain ⟨H,hH,ht,he⟩ := Channel.normalize_labelGram (S := labels a b P)
    (Label.table_nonneg _ _ hp)
  exact ⟨H,hH,ht,fun w => (he w).trans (by rw [label_mass a b hq hz hP])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
