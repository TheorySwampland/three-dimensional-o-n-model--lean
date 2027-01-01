module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Private
import Mathlib.Tactic.Ring

/-! Read the antichain under a law with only its live later rows.
At a root the dummy likelihood cancels against the marked factor
in the same finite sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

variable [Fintype B] (q : Law B) (K : Rules B m)

def dummy (q : Law B) (z : ↥L.nodes → B) (i : ↥L.nodes) :=
  if i.val.1 = 0 then q.mass (z i) else 1

theorem dummy_prod (z : ↥L.nodes → B) :
    (∏ i, dummy q z i) = ∏ i, q.mass (cohort z i) := by
  have he : Function.Injective (first L) :=
    fun _ _ h => Subtype.ext (congrArg Prod.snd (congrArg Subtype.val h))
  rw [← prod_subset (subset_univ (univ.image (first L))),prod_image he.injOn]
  · exact prod_congr rfl fun i _ => ite_eq_left rfl
  rintro ⟨⟨_|j,v⟩,hv⟩ _ hn
  · exact (hn (mem_image.mpr ⟨⟨v,(L.base _).mp hv⟩,mem_univ _,rfl⟩)).elim
  exact ite_eq_right (Nat.succ_ne_zero j)

theorem dummy_mass (z : ↥L.nodes → B) :
    (chain q K L).mass () z = (∏ i, q.mass (cohort z i)) * ∏ i, laterWeight K z i := by
  rw [← dummy_prod,← prod_mul_distrib]
  refine prod_congr rfl ?_
  rintro ⟨⟨_|j,v⟩,hv⟩ _ <;> simp [chain,node,dummy,laterWeight]

open Precision (marked)

def localWeight (q : Law B) (p : ↥L.leaf → Law (Word B m)) (W : ↥L.leaf → Word B m → ℝ)
    (H : Word B m → Law B) (x : ↥L.leaf → B) :=
  (∏ i, marked p W (fun _ => H) i (x i)) / ∏ i, q.mass (x i)

variable [Nonempty B]

attribute [local instance 2000] nodeDecidable

theorem cut (p : ↥L.leaf → Law (Word B m)) (W : ↥L.leaf → Word B m → ℝ)
    (H : Word B m → Law B)
    (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z) (g : (↥A → B) → ℝ) :
    (∑ z, occupy p W H K z * g (stops A ha z)) =
      ((trim q K A).law ()).mean (fun z => localWeight q p W H (cohort z) * g (stops A ha z)) := by
  rw [← prune,Law.mean]
  refine sum_congr rfl fun z _ => ?_
  change occupy p W H K z * _ = (chain q K L).mass () z * _
  rw [dummy_mass,occupy,localWeight]
  have hh : 0 < ∏ i, q.mass (cohort z i) := prod_pos fun _ _ => Law.positive ..
  have ho := mul_div_cancel₀ (∏ i, marked p W (fun _ => H) i (cohort z i)) hh.ne'
  conv_rhs => rw [mul_assoc,mul_left_comm,← mul_assoc (∏ i, q.mass (cohort z i)),ho]
  ring

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
