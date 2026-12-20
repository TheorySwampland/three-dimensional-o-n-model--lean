module

public import ONModel3D.StatisticalMechanics.FixedCenter.Word
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Coordinate

/-! The one-dimensional direction in center-plane/twoblock.md, lines 9–20.
Both choices of conjugation yield the same real sign. Repeated sites
therefore contribute to the same exponent in the finite-spin monomial. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison (sign_single)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

theorem angular_signDir {V : Type} [Fintype V] (p : Letters V) :
    ∃ n : V → ℕ, angular signDir p = monomial n := by
  classical
  induction p with
  | nil =>
    refine ⟨0, funext fun z => ?_⟩
    simp [angular, cosine, word]
  | cons ib p ih =>
    obtain ⟨i, b⟩ := ib
    obtain ⟨n, hn⟩ := ih
    refine ⟨Pi.single i 1 + n, funext fun z => ?_⟩
    have he : letter b (signDir (z i)) = (sign (z i) : ℂ) := by
      cases b <;> simp [letter, signDir]
    rw [monomial_add, sign_single, ← hn, angular, cosine, word, Function.comp_apply,
      he, Complex.re_ofReal_mul]
    rfl

theorem ordered_signs : Ordered signs := by
  classical
  constructor
  · intro V E _ _ x y J h hJ hh p
    obtain ⟨n, hn⟩ := angular_signDir p
    have hm := monotone_signMean x y hJ hh n
    rw [← average_signDir, ← hn] at hm
    exact hm
  · intro V E _ _ x y J h hJ hh p u
    obtain ⟨n, hn⟩ := angular_signDir p
    have hm := signMean_mem x y hJ hh n u
    rw [← average_signDir, ← hn] at hm
    exact hm
  · intro V E _ _ x y J h hJ hh p i u
    obtain ⟨n, hn⟩ := angular_signDir p
    have hf : face signDir i = monomial (Pi.single i 1) :=
      funext fun z => (sign_single i z).symm
    have hm : monomial n * monomial (Pi.single i 1) = monomial (n + Pi.single i 1) :=
      funext fun z => (monomial_add _ _ z).symm
    have ha := signMean_mul_le x y hJ hh n (Pi.single i 1) u
    rw [← average_signDir, ← average_signDir, ← average_signDir, ← hm, ← hn, ← hf] at ha
    exact ha

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
