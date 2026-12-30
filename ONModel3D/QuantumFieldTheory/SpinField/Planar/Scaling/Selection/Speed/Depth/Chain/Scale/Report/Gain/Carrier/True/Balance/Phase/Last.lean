module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Phase.Mask
import Mathlib.Tactic.Ring

/-! Telescoping follows by removing the last site. The comparison of
the remaining sites is unaffected at every depth or translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance.Phase

open Finset
open scoped Classical

theorem drop_last (p : ℕ) {V : Finset Site} {z v : Site}
    (hmax : ∀ x ∈ V, address p (z+x) ≤ address p (z+v)) :
    before p V v z = V.erase v ∧
    ∀ x ∈ V.erase v, before p V x z = before p (V.erase v) x z := by
  constructor
  · ext x
    rw [before,mem_filter,mem_erase]
    refine ⟨fun h => ⟨fun hx => h.2.ne (by rw [hx]),h.1⟩,fun h => ⟨h.2,?_⟩⟩
    exact lt_of_le_of_ne (hmax x h.2) (fun he => h.1 (add_left_cancel
      (address_injective p he)))
  intro x hx
  ext y
  rw [before,before,mem_filter,mem_filter,mem_erase]
  refine ⟨fun h => ⟨⟨?_,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  intro hy
  rw [hy] at h
  exact (not_lt_of_ge (hmax x (mem_erase.mp hx).2)) h.2

theorem telescope (p : ℕ) (V : Finset Site) (z : Site) (H : Finset Site → ℝ) :
    ∑ x ∈ V, (H (before p V x z) - H (insert x (before p V x z))) = H ∅ - H V := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl | h
    · simp
    obtain ⟨v,hv,hl⟩ := exists_max_image V (fun x => address p (z+x)) h
    obtain ⟨he,hi⟩ := drop_last p (z := z) (v := v) hl
    have hs : ∑ x ∈ V.erase v, (H (before p V x z) - H (insert x (before p V x z))) =
        H ∅ - H (V.erase v) := by
      refine (sum_congr rfl (fun x hx => ?_)).trans (ih _ (erase_ssubset hv))
      rw [hi x hx]
    rw [← sum_erase_add _ _ hv,hs,he,insert_erase hv]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance.Phase
end
