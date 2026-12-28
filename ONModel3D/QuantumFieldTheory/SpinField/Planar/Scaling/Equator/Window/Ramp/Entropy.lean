module

public import UniqueCFT.Entropy.SubmodularInfo
import Mathlib.Tactic.Linarith

/-! Information inequalities for two private reports. The two estimates
on the child gaps are applied before the extra readings are revealed. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp

open UniqueCFT.Entropy Finset

variable {ι : Type*} [DecidableEq ι] {S : Finset ι → ℝ} {P Q U V L R D J : Finset ι}

/-- Add the extra report to the second wing, then use the chain rule. -/
theorem reveal (h : Submodular S) (hd : Disjoint P D) (Q J : Finset ι) :
    cmi S P J Q ≤ cmi S P J D + cmi S P (J ∪ D) Q := by
  rw [← cmi_chain, union_comm D Q, cmi_chain]
  exact le_add_of_nonneg_right (h.cmi_nonneg_of_disjoint hd)

/-- Private processing through U. The data D, although moved to the
conditioning set, must be generated through the very same U as Q. -/
theorem process (h : Submodular S) (hp : Disjoint P U) (hd : Disjoint P D)
    (hm : cmi S P (J ∪ U) (D ∪ Q) = 0) :
    cmi S P (J ∪ D) Q ≤ cmi S P J U := by
  have e := reveal h hp (D ∪ Q) J
  rw [hm, add_zero, cmi_chain] at e
  exact (le_add_of_nonneg_left (h.cmi_nonneg_of_disjoint hd)).trans e

/-- Bound the residual by two endpoint errors and the information
between independent-noise readings at opposite ends. The Markov
equalities are local to the respective ends. -/
theorem two_ends (h : Submodular S) (hp : Disjoint P U) (hq : Disjoint Q V)
    (hpd : Disjoint P D) (hqd : Disjoint Q D) (hql : Disjoint Q L) (hlr : Disjoint L R)
    (hm : cmi S P (J ∪ L ∪ U) (D ∪ Q) = 0)
    (hn : cmi S Q (J ∪ R ∪ V) (D ∪ L) = 0) :
    cmi S P (J ∪ D) Q ≤ cmi S P (J ∪ L) U + cmi S V (J ∪ R) Q +
      cmi S L (J ∪ D) R := by
  have el := process h hp hpd hm
  have er := process h hq hqd hn
  rw [show J ∪ L ∪ D = J ∪ D ∪ L by ac_rfl, cmi_symm S P _ Q] at el
  rw [show J ∪ R ∪ D = J ∪ D ∪ R by ac_rfl, cmi_symm S Q _ L, cmi_symm S Q _ V] at er
  have e := reveal h hql P (J ∪ D)
  have f := reveal h hlr Q (J ∪ D)
  rw [cmi_symm S L _ Q] at f
  rw [cmi_symm S P _ Q]
  exact e.trans (by linarith only [el, er, f])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp
