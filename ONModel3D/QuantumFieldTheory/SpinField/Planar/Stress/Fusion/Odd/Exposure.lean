module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Split

/-!
# Bounding a pure packet by its genuinely mixed assignments

Two leading positive signs are kept fixed. Only the all-first
assignment in the same-sheet sum is not mixed. Removing just that
one summand costs the number of all sign assignments.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Filter NonGaussian QFTInfra.Foundation Scaling.Collision
open Scaling.Collision.Odd
open Scaling.Collision.Replica hiding price pack
open Scaling.Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open Free (Legs)
open Gate (pack)
open scoped Topology
open Probe (assign)

private theorem remove_one {I : Type} [Fintype I] (i : I) (F G : I → ℝ) {R : ℝ}
    (hr : 0 ≤ R) (h : |∑ j, F j| ≤ ∑ j, G j)
    (hf : ∀ j, j ≠ i → |F j| ≤ R) (hg : ∀ j, |G j| ≤ R) :
    |F i| ≤ 2 * (Fintype.card I : ℝ) * R := by
  classical
  have hh : (∑ j, G j) ≤ (Fintype.card I : ℝ) * R := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => (le_abs_self _).trans (hg j))
  have hm : |∑ j ∈ Finset.univ.erase i, F j| ≤ (Fintype.card I : ℝ) * R := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun j hj => hf j (Finset.mem_erase.mp hj).1)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) hr
  have he : (∑ j, F j) - ∑ j ∈ Finset.univ.erase i, F j = F i :=
    sub_eq_of_eq_add (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  exact (congrArg abs he.symm).le.trans ((abs_sub _ _).trans
    ((add_le_add (h.trans hh) hm).trans_eq (by ring)))

theorem pure_le (S : Stack) {ν : State} (hν : IsFreeBoundaryState betaChi ν)
    (z : UnitFn) (n : ℕ) (Γ : Gauge) {L : ℝ} (hL : 0 < L) (P N A B : List Site)
    (ha : A.length = B.length + 1) (hb : 0 < B.length) {R : ℝ} (hr : 0 ≤ R)
    (hm : ∀ U V : Legs, U.map Prod.snd = A → V.map Prod.snd = B → Mixed U V →
      |foldedAt S ν z n Γ L P N U V| ≤ R) :
    |foldedAt S ν z n Γ L P N (pack A) (pack B)| ≤ (2:ℝ)^(2*B.length) * R := by
  rcases A with _ | ⟨p,A⟩
  · simp at ha
  rcases A with _ | ⟨q,A⟩
  · simp only [List.length_cons, List.length_nil] at ha
    omega
  let I := (Fin A.length → Bool) × (Fin B.length → Bool)
  let i : I := (fun _ => true, fun _ => true)
  let F (a : Bool) (s : I) := foldedAt S ν z n Γ L P N
    ((true,p)::(a,q)::assign A s.1) (assign B s.2)
  have he (a : Bool) : (∑ j, F a j) = block (foldedAt S ν z n Γ L P N) A B p q true a := by
    rw [show (∑ j, F a j) = _ from Fintype.sum_prod_type (F a)]
    rfl
  have hi : |∑ j, F true j| ≤ ∑ j, F false j := by
    rw [he,he]
    exact block_bound S z n Γ P N A B p q hν hL
  have hc : 2 * (Fintype.card I : ℝ) = (2:ℝ)^(2*B.length) := by
    simp only [I,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      Nat.cast_pow,Nat.cast_ofNat,← pow_add]
    rw [mul_comm,← pow_succ]
    congr 1
    simp only [List.length_cons] at ha
    omega
  rw [← full_block S ν z n Γ L P N p q A B,← hc]
  exact remove_one i (F true) (F false) hr hi
    (fun j hj => hm _ _ (by simp) (Probe.assign_snd _ _) (mixed_same p q A B j hj))
    (fun j => hm _ _ (by simp) (Probe.assign_snd _ _) (mixed_split p q _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
