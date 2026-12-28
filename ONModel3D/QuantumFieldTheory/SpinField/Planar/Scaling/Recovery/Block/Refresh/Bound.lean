module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Refresh.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Refresh.Step
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Replacing a finite family of spatial observations

Charge each replacement its own integrated density error. The full
observations at the remaining indices may be included in the second
marginal of the corresponding joint density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Refresh

open MeasureTheory
open Compact (Joint)
open Variation (project)

variable {Ω L I : Type} [m : MeasurableSpace Ω]
    [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : I → Ω → L} {Y : Ω → ℝ}
    {A D : I → MeasurableSpace Ω} {K : I → Ω × Ω → ℝ} {ε : ℝ}

theorem telescope [DecidableEq I]
    (ha : ∀ i, A i ≤ m) (hd : ∀ i, D i ≤ m)
    (hc : ∀ i j, j ≠ i → A j ≤ D i)
    (hu : ∀ i, Measurable[A i] (u i))
    (hk : ∀ i, Joint μ (A i) (D i) (K i))
    (he : ∀ i, (∫ q, |K i q - project μ (u i) (K i) q| ∂μ.prod μ) ≤ ε)
    (hy : ∀ i, Measurable[D i] Y) (hY : ∀ x, |Y x| ≤ 1)
    (s : Finset I) :
    risk μ (stage A u ∅) Y ≤ risk μ (stage A u s) Y + 4 * (s.card:ℝ) * ε := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨C,hC,h₁,h₂⟩ := change_stage hi hu (hc i)
    have ht := step (m := m) (ha i) (hd i) hC (hu i) (hk i) (hy i) hY
    have hl := ht.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (he i) (show (0:ℝ) ≤ 4 by norm_num)))
    rw [h₁] at ih
    rw [h₂,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact ih.trans ((add_le_add hl le_rfl).trans_eq (by ring))

theorem bound [Fintype I]
    (ha : ∀ i, A i ≤ m) (hd : ∀ i, D i ≤ m)
    (hc : ∀ i j, j ≠ i → A j ≤ D i)
    (hu : ∀ i, Measurable[A i] (u i))
    (hk : ∀ i, Joint μ (A i) (D i) (K i))
    (he : ∀ i, (∫ q, |K i q - project μ (u i) (K i) q| ∂μ.prod μ) ≤ ε)
    (hy : ∀ i, Measurable[D i] Y) (hY : ∀ x, |Y x| ≤ 1)
    (hm : Measurable Y) :
    (∫ x, ((μ[Y | ⨆ i, A i]) x -
      (μ[Y | MeasurableSpace.comap (fun x i => u i x) inferInstance]) x)^2 ∂μ) ≤
        4 * (Fintype.card I:ℝ) * ε := by
  classical
  have ht := telescope ha hd hc hu hk he hy hY Finset.univ
  rw [empty_stage,full_stage,Finset.card_univ] at ht
  have hs : MeasurableSpace.comap (fun x i => u i x) inferInstance ≤ ⨆ i, A i := by
    rw [MeasurableSpace.comap_process_pi u]
    exact iSup_mono fun i => (hu i).comap_le
  rw [nested (iSup_le ha) hs hm hY] at ht
  exact le_of_add_le_add_left ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Refresh
end
