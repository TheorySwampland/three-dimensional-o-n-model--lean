module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Merge
import Mathlib.Tactic.Ring

/-! An occupied cell can have many preimages. A local multiplicity bound still pays only a constant per occupied cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum

open Finset
open scoped Classical

variable {I J R : Type} [DecidableEq J]
    {X Y V : Finset I} {A B : Finset J} (ι : I → J)

variable {K : ℕ} (h : ∀ j, (V.filter (fun i => ι i = j)).card ≤ K)

include h

theorem split_count (A : Finset J) :
    (splits ι V A).card ≤ (2^K)^A.card := by
  let W := A.biUnion fun j => V.filter fun i => ι i = j
  have hw : W.card ≤ K*A.card := by
    refine card_biUnion_le.trans ((sum_le_sum fun j _ => h j).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
  have he : splits ι V A ⊆ W.powerset := by
    intro X hx
    obtain ⟨hx₀,rfl⟩ := (splits_iff ι).mp hx
    exact mem_powerset.mpr fun i hi => mem_biUnion.mpr
      ⟨ι i,mem_image_of_mem ι hi,mem_filter.mpr ⟨hx₀ hi,rfl⟩⟩
  refine (card_le_card he).trans ?_
  rw [card_powerset,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hw

theorem grouped_bound [NormedAddCommGroup R] {f : Finset I → R} {q D : ℝ}
    (hd : 0 ≤ D) (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hf : ∀ X ⊆ V, ‖f X‖ ≤ D * q ^ X.card) (A : Finset J) :
    ‖grouped ι V f A‖ ≤ D * ((2:ℝ)^K * q) ^ A.card := by
  have hv : ((splits ι V A).card:ℝ) ≤ ((2:ℝ)^K)^A.card := by
    exact_mod_cast split_count ι h A
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ splits ι V A, D * q ^ A.card := by
      refine sum_le_sum fun X hx => ?_
      obtain ⟨hx₀,rfl⟩ := (splits_iff ι).mp hx
      exact (hf X hx₀).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hq hq₁ card_image_le) hd)
    _ ≤ ((2:ℝ)^K)^A.card * (D * q ^ A.card) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hv (mul_nonneg hd (pow_nonneg hq _))
    _ = _ := by rw [mul_pow]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
