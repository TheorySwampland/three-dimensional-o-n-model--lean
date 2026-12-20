module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Delete
import Mathlib.Tactic.Ring

/-! The exterior word estimate in continuity/scalar-phase/README.md,
§2.3. Deleting one exterior factor implements the character expansion
of the complement, using the two-copy comparison of finite.md. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {S T D : Finset E} {β : ℝ}

private noncomputable def gap (S T : Finset E) (t : E → V → ℕ) (β : ℝ) (p q : V → ℕ) : ℝ :=
  numerator S t (fun _ => β) (p+q) -
    expectation T t (fun _ => β) p * numerator S t (fun _ => β) q

omit [DecidableEq E] in
private theorem gap_nonneg (t : E → V → ℕ) (hb : 0 ≤ β) (ht : T ⊆ S) (p q : V → ℕ) :
    0 ≤ gap S T t β p q := by
  have hk : ∀ _e ∈ S, 0 ≤ β := fun _ _ => hb
  refine sub_nonneg.mpr ((mul_le_mul_of_nonneg_right
    (expectation_mono ht t (fun _ => β) hk p)
    (numerator_nonneg S t (fun _ => β) hk q)).trans ?_)
  rw [expectation, div_mul_eq_mul_div, div_le_iff₀ (partition_pos _ _ _)]
  exact (numerator_mul_le S t (fun _ => β) hk p q).trans_eq (mul_comm _ _)

private theorem gap_insert (t : E → V → ℕ) (hb : 0 ≤ β) (ht : T ⊆ S)
    {e : E} (he : e ∈ S) (hn : e ∉ T) (p q : V → ℕ) :
    Real.tanh β * gap S T t β p (q+t e) ≤ gap S T t β p q := by
  have hu : T ⊆ S.erase e := fun i hi =>
    Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hi), ht hi⟩
  have hid : gap (S.erase e) T t β p q =
      Real.cosh β * gap S T t β p q - Real.sinh β * gap S T t β p (q+t e) := by
    unfold gap
    rw [numerator_erase t _ he, numerator_erase t (fun _ => β) he q, add_assoc p q (t e)]
    ring
  have h := gap_nonneg t hb hu p q
  rw [hid, sub_nonneg] at h
  rw [Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div, div_le_iff₀ (Real.cosh_pos _)]
  exact h.trans_eq (mul_comm _ _)

private theorem gap_word (t : E → V → ℕ) (hb : 0 ≤ β) (ht : T ⊆ S)
    (hd : D ⊆ S) (hdis : Disjoint T D) (p : V → ℕ) :
    Real.tanh β ^ D.card * gap S T t β p (∑ e ∈ D, t e) ≤ gap S T t β p 0 := by
  have hv : 0 ≤ Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hb) (Real.cosh_pos _).le
  induction D using Finset.induction_on with
  | empty => simp
  | insert e D he ih =>
    have hin : e ∈ S := hd (Finset.mem_insert_self e D)
    have hout : e ∉ T := fun h => Finset.disjoint_left.mp hdis h (Finset.mem_insert_self e D)
    have hs : D ⊆ insert e D := Finset.subset_insert ..
    rw [Finset.card_insert_of_notMem he, Finset.sum_insert he, add_comm (t e),
      pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (gap_insert t hb ht hin hout p _) (pow_nonneg hv _)).trans
      (ih (hs.trans hd) (hdis.mono_right hs))

theorem complement (t : E → V → ℕ) (hb : 0 < β) (ht : T ⊆ S) (hd : D ⊆ S)
    (hdis : Disjoint T D) (p : V → ℕ) :
    let q := ∑ e ∈ D, t e
    let M := fun A => expectation A t (fun _ => β)
    Real.tanh β ^ D.card * (M S (p+q) - M S p * M S q) ≤ M S p - M T p := by
  let q := ∑ e ∈ D, t e
  let k := fun _ : E => β
  have hv : 0 ≤ Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hb.le) (Real.cosh_pos _).le
  have hk : ∀ e ∈ S, 0 ≤ k e := fun _ _ => hb.le
  have hq : 0 ≤ expectation S t k q :=
    div_nonneg (numerator_nonneg S t k hk q) (partition_pos _ _ _).le
  have hz := partition_pos S t k
  have he (r : V → ℕ) : gap S T t β p r / numerator S t k 0 =
      expectation S t k (p+r) - expectation T t k p * expectation S t k r := by
    rw [gap, sub_div, mul_div_assoc]
    rfl
  have h := div_le_div_of_nonneg_right (gap_word t hb.le ht hd hdis p) hz.le
  rw [mul_div_assoc, he, he, add_zero, show expectation S t k 0 = 1 from div_self hz.ne',
    mul_one] at h
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (expectation_mono ht t k hk p) hq) _) (pow_nonneg hv _)) h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
