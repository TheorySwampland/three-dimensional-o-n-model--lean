module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Partial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Bound

/-! Identify the initial stopped measurement before revealing any private letter. The partially integrated tests remain real functions taking values in the unit interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

variable [Fintype B] (q : Law B) (K : Rules B m) (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (g : (↥A → B) → ℝ)

variable {j : ℕ} {V Y : Finset Site}

theorem waiting_initial [Nonempty B] {R : ℕ} (hi : Stationary.Interior A R)
    (z : ↥L.nodes → B) (x : ↥(box R) → B) :
    central K ha g x = waiting q K ha g 0 z x := by
  rw [central,later_zero q,waiting]
  refine later_uses q K ha g 0 _ _ ?_
  rintro ⟨⟨j,y⟩,hy⟩ hh
  obtain ⟨hs,he|⟨he,_⟩⟩ := mem_filter.mp hh
  · change j = 0 at he
    subst j
    have hv : y ∈ box R := hi ⟨y,(L.base y).mp hy⟩ hs
    rw [fill,overwrite,dite_eq_left hv,dite_eq_left (And.intro rfl hv)]
  exact (Nat.not_lt_zero _ he).elim

theorem waiting_bound (hg : ∀ x, g x ∈ Set.Icc 0 1) (j : ℕ)
    (z : ↥L.nodes → B) (x : ↥V → B) : waiting q K ha g j z x ∈ Set.Icc 0 1 := by
  let p := chain q K L
  let w := overwrite j z x
  let S := future A j
  have h (y : ↥L.nodes → B) : 0 ≤ ∏ i, p.slot () w S y i :=
    prod_nonneg fun _ _ => ite_nonneg (Law.positive ..).le (ite_nonneg zero_le_one le_rfl)
  change p.eval () w S (g ∘ stops A ha) ∈ Set.Icc 0 1
  constructor
  · exact sum_nonneg fun y _ => mul_nonneg (h y) (hg _).1
  exact le_trans (b := p.eval () w S (fun _ => 1))
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg _).2 (h y)) (p.eval_one _ _ _).le

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
