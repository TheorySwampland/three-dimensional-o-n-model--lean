module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Operator
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Keep the probe indices distinct. A subset chooses the positive double charges and a separate subset chooses the marks already spent on the paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe

open MeasureTheory Occupation
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q r w : I → ℝ} {a b x : I} {p n : I → ℕ}
    {T : Table I} {k m : ℕ}

variable {J : Type} [DecidableEq J] {S U : Finset J} {j : J}
    {Y : J → I} {L : (I → ℕ) → (I → ℕ) → ℝ}

def doubled (Y : J → I) (S : Finset J) := ∑ j ∈ S, double (Y j)

def signs (Y : J → I) (S : Finset J) (L : (I → ℕ) → (I → ℕ) → ℝ) (p n : I → ℕ) :=
  (∑ U ∈ S.powerset, L (p+doubled Y U) (n+doubled Y (S \ U))) / 2^S.card

def spendOn (Y : J → I) (S : Finset J) (Q q : I → ℝ) := ∏ i ∈ S, (Q (Y i) - q (Y i))

def expand (Y : J → I) (S : Finset J) (Q q : I → ℝ) (L : (I → ℕ) → (I → ℕ) → ℝ)
    (p n : I → ℕ) := ∑ U ∈ S.powerset, spendOn Y U Q q * signs Y (S \ U) L p n

omit [Fintype I] in
theorem signs_insert (Y : J → I) (hj : j ∉ S) (L : (I → ℕ) → (I → ℕ) → ℝ) (p n : I → ℕ) :
    signs Y (insert j S) L p n =
      (signs Y S L (p + double (Y j)) n + signs Y S L p (n + double (Y j))) / 2 := by
  rw [signs,signs,signs,Finset.sum_powerset_insert hj,Finset.card_insert_of_notMem hj,
    pow_succ,← add_div,div_div,add_comm]
  congr 1
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun U hU => ?_)
    (Finset.sum_congr rfl fun U hU => ?_)
  · rw [Finset.insert_sdiff_insert,Finset.sdiff_insert_of_notMem hj,doubled,
      Finset.sum_insert (Finset.notMem_mono (Finset.mem_powerset.mp hU) hj),← add_assoc]
    rfl
  have hh := Finset.notMem_mono (Finset.mem_powerset.mp hU) hj
  rw [Finset.insert_sdiff_of_notMem _ hh,show doubled Y (insert j (S \ U)) =
    double (Y j) + doubled Y (S \ U) from Finset.sum_insert
      (fun h => hj (Finset.mem_sdiff.mp h).1),← add_assoc]

omit [Fintype I] in
theorem expand_insert (Y : J → I) (hj : j ∉ S) (Q q : I → ℝ)
    (L : (I → ℕ) → (I → ℕ) → ℝ) (p n : I → ℕ) :
    expand Y (insert j S) Q q L p n =
      (Q (Y j)-q (Y j))*expand Y S Q q L p n +
      (expand Y S Q q L (p+double (Y j)) n + expand Y S Q q L p (n+double (Y j))) / 2 := by
  simp only [expand,Finset.sum_powerset_insert hj]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hh := Finset.notMem_mono (Finset.mem_powerset.mp hU) hj
  rw [Finset.insert_sdiff_insert,Finset.sdiff_insert_of_notMem hj,Finset.insert_sdiff_of_notMem _ hh,
    signs_insert Y (fun h => hj (Finset.mem_sdiff.mp h).1),spendOn,spendOn,Finset.prod_insert hh]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe
end
