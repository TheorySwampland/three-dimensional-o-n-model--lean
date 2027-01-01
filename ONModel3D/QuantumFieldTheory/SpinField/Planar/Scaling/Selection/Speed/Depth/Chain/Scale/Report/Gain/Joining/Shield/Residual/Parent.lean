module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Coarse

/-! A complete unpriced tree exposes exactly its first word law.
The statement holds for arbitrary real weights at the first rows. -/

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

variable [Fintype B] [Nonempty B]
    (H : Word B m → Law B) (K : Rules B m)

theorem term_total (x : ↥L.leaf → Word B m) :
    ∑ z : ↥L.nodes → B, term (fun i => topRule H K i.val) (pack x z) = 1 := by
  let p := Law.array fun i => H (x i)
  have hh (w : ↥L.leaf → B) :
      (∑ z : ↥L.nodes → B, if cohort z = w then ∏ i, laterWeight K z i else 0) = 1 := by
    simpa only [relay,mul_one] using relay_one (H Classical.ofNonempty) K w
  calc
    _ = ∑ z : ↥L.nodes → B, ∑ w : ↥L.leaf → B,
        p.mass w * (if cohort z = w then ∏ i, laterWeight K z i else 0) := by
      refine sum_congr rfl fun z _ => ?_
      simp only [split_term,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,p]
    _ = 1 := by
      rw [sum_comm]
      simp only [← mul_sum,hh,mul_one,p.total]

theorem exposed_root (P : (↥L.leaf → Word B m) → ℝ) (f : (↥L.leaf → Word B m) → ℝ) :
    value (L := L) P (fun i => topRule H K i.val) (f ∘ root) = ∑ x, P x * f x := by
  rw [value,← Equiv.sum_comp (unpack L B),Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  change (∑ z : ↥L.nodes → B, P x * term _ (pack x z) * f x) = _
  rw [← sum_mul,← mul_sum,term_total,mul_one]

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
