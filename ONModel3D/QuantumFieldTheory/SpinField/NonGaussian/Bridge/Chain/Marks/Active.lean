module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Split

/-! The operator for a fixed number of active chains assigns each of them at least one of the labelled windows. Additional unmarked chains can be moved past these operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
  {b c : Kernel I} {F H : Reading I} {q r u : I → ℝ} {v : J → I → ℝ≥0∞}
  {S T : Finset J} {k n j : ℕ}

def active (b : Kernel I) (v : J → I → ℝ≥0∞) : ℕ → Finset J → Reading I → Reading I
  | 0, S, F => if S = ∅ then F else 0
  | k+1, S, F => fun q => ∑ U ∈ S.powerset.erase ∅,
      act (assigned v U b) (active b v k (S \ U) F) q

theorem active_measurable (b : Kernel I) (v : J → I → ℝ≥0∞) (k : ℕ)
    (S : Finset J) (hf : Measurable F) : Measurable (active b v k S F) := by
  induction k generalizing S with
  | zero => rw [active];split;exact hf;exact measurable_const
  | succ k ih =>
    rw [active]
    exact Finset.measurable_fun_sum _ fun U _ => measurable_act _ (ih _)

theorem active_zero (b : Kernel I) (v : J → I → ℝ≥0∞) (hk : S.card < k)
    (F : Reading I) : active b v k S F = 0 := by
  induction k generalizing S with
  | zero => omega
  | succ k ih =>
    funext q
    rw [active,Pi.zero_apply]
    refine Finset.sum_eq_zero fun U hu => ?_
    have ht := Finset.mem_erase.mp hu
    rw [ih (by rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp ht.2)]
               have hh := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp ht.1)
               have hu := Finset.card_le_card (Finset.mem_powerset.mp ht.2)
               omega)]
    exact act_zero _ _

theorem active_mono (b : Kernel I) (v : J → I → ℝ≥0∞) (k : ℕ) (S : Finset J)
    (hq : 0 ≤ q) (hh : ∀ r, 0 ≤ r → r ≤ q → F r ≤ H r) :
    active b v k S F q ≤ active b v k S H q := by
  induction k generalizing S q with
  | zero => rw [active,active];split;exact hh _ hq le_rfl;exact le_rfl
  | succ k ih =>
    rw [active,active]
    exact Finset.sum_le_sum fun U _ => below _ hq fun r hr hu =>
      ih _ hr fun s hs ht => hh _ hs (ht.trans hu)

theorem active_comm (b c : Kernel I) (v : J → I → ℝ≥0∞) (k : ℕ) (S : Finset J)
    (hf : Measurable F) : act c (active b v k S F) = active b v k S (act c F) := by
  induction k generalizing S with
  | zero =>
    rw [active,active]
    split
    · rfl
    exact funext (act_zero c)
  | succ k ih =>
    funext q
    rw [active,active,act_sum _ _ (f := fun U => act (assigned v U b) (active b v k (S \ U) F))
      (fun _ _ => measurable_act _ (active_measurable _ _ _ _ hf))]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [act_comm c _ (active_measurable _ _ _ _ hf),ih]

theorem counted_succ (b : Kernel I) (v : J → I → ℝ≥0∞) (k : ℕ) (S : Finset J) (F : Reading I) :
    counted b v (k+1) S F q = act b (counted b v k S F) q +
      ∑ U ∈ S.powerset.erase ∅, act (assigned v U b) (counted b v k (S \ U) F) q := by
  simp only [counted]
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset S),Finset.sdiff_empty]
  simp [assigned]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks
end
