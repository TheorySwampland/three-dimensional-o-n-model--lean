module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Stationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separated stationary alarms with an additive error small enough for the whole selection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory Finset Reference

local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} {f : Site → (Site → A) → ℝ} {I : Finset Site} {r t : ℕ}

theorem group_reads (hf : ∀ z ∈ I, Reads (moveBox z (box r)) (f z)) :
    Reads (I.biUnion fun z => moveBox z (box r)) (fun w => ∏ z ∈ I, f z w) := by
  refine ⟨fun _ _ he => prod_congr rfl fun z hz => (hf z hz).support fun x hx =>
    he x (mem_biUnion.mpr ⟨z,hz,hx⟩),fun w => prod_nonneg fun z hz => (hf z hz).pos w,?_⟩
  exact fun w => prod_le_one₀ (fun z hz => (hf z hz).pos w) fun z hz => (hf z hz).unit w

variable [MeasurableSpace A] {p : Letters A} {d c J b : ℝ}

/-- Peel one event off the selection at a time. The additive error
at each step is absorbed in the prescribed product bound. -/
theorem Separated.selection (h : Separated p d c J)
    (hr : r ≤ t) (hv : (r:ℝ)+1 ≤ d^c*t)
    (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hJ : d^J ≤ b^I.card/2)
    (hf : ∀ z ∈ I, Reads (moveBox z (box r)) (f z))
    (hp : ∀ z ∈ I, 2*expect p (f z) ≤ b/2)
    (hd : (I : Set Site).Pairwise (fun x y => 2*(t:ℝ) < dist x y)) :
    expect p (fun w => ∏ z ∈ I, f z w) ≤ b^I.card := by
  induction I using Finset.induction_on with
  | empty => simp [expect]
  | @insert z I hz ih =>
    have hf' := fun y (hy : y ∈ I) => hf y (mem_insert_of_mem hy)
    have hg := group_reads (I := I) hf'
    have he : Disjoint (I.biUnion fun y => moveBox y (box r)) (moveBox z (box t)) := by
      refine (disjoint_biUnion_left _ _ _).mpr fun y hy => separate ?_
      have h' := hd (mem_insert_of_mem hy) (mem_insert_self z I) (fun h => hz (h ▸ hy))
      linarith only [h',(Nat.cast_le.mpr hr : (r:ℝ) ≤ t)]

    have hJ' : d^J ≤ b^I.card/2 := hJ.trans (div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one hb hb' (card_le_card (subset_insert _ _))) zero_le_two)
    have hprev := ih hJ' hf' (fun y hy => hp y (mem_insert_of_mem hy))
      (fun _ hx _ hy hxy => hd (mem_insert_of_mem hx) (mem_insert_of_mem hy) hxy)
    have h₁ := h.test (hf z (mem_insert_self _ _)) hg he hv
    have h₂ := mul_le_mul (hp z (mem_insert_self _ _)) hprev (hg.expect_nonneg p)
      (div_nonneg hb zero_le_two)
    simp only [prod_insert hz]
    refine h₁.trans ((add_le_add h₂ hJ).trans_eq ?_)
    rw [card_insert_of_notMem hz,pow_succ]
    ring

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
