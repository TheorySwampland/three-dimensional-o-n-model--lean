module

public import UniqueCFT.Entropy.Pulse.Platform
public import UniqueCFT.Entropy.WordConditional

/-! Compare a short piece to three monotone sweeps. On either side the
other observation can be the whole exterior of a smaller frame. In the
middle it is a strip on the opposite side of the junction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {P Q X D E Y L U G O : VonNeumannAlgebra H}

/-- A comparison sweep starts at D and ends at E, with a fixed
observation Y. The intermediate base B can include the part of
the swept strip already present in P. -/
def Covers (P Q X D E Y : VonNeumannAlgebra H) : Prop :=
  Approximable Y ∧ Apart E Y ∧ ∃ B, D ≤ B ∧ B ≤ P ∧ Q ≤ join B Y ∧ join B X ≤ E

theorem Covers.bound (h : Covers P Q X D E Y) (v : Vacuum ξ) (hp : Apart P X) :
    chargeAt ξ P Q X ≤ chargeAt ξ D E Y := by
  obtain ⟨hy,he,B,hd,hb,hq,hx⟩ := h
  have hk := he.mono hx le_rfl
  have h₁ := hk.mono (le_join_left ..) le_rfl
  have h₂ := hk.mono (le_join_right ..) le_rfl
  have h₃ := hp.mono hb le_rfl
  refine (chargeAt_le_of_interval v.unit hb hq hp (h₃.join_left h₂.symm)).trans ?_
  exact (FiniteChain.info_le v.finite v.unit (adjoins ξ) hy h₁.symm h₂.symm h₃).trans
    (chargeAt_le_of_interval v.unit hd hx h₁ he)

/-- If the base and far side agree in the frame, one sweep suffices. -/
theorem single_sweep (v : Vacuum ξ) (ha : Approximable X) (hp : Apart P X)
    (hy : Apart P Q) (hy' : Apart X Q) (h : Covers P (join P Q) X D E Y) :
    chargeAt ξ P (join P X) Q ≤ chargeAt ξ D E Y :=
  (FiniteChain.info_le v.finite v.unit (adjoins ξ) ha hp.symm hy' hy).trans (h.bound v hp)

/-- Enlarge the difference of the two conditioning algebras, then
insert the same portion G of the exterior O on each side. -/
theorem bracket (hξ : ‖ξ‖ = 1) (hp : Apart P X) (hl : L ≤ P) (hu : Q ≤ join U O)
    (he : L ≤ U) (hg : G ≤ O) (hx : Apart (join U O) X) :
    chargeAt ξ P Q X ≤ chargeAt ξ L (join L O) X +
      chargeAt ξ (join L G) (join U G) X + chargeAt ξ U (join U O) X := by
  have h₁ := join_mono he (le_refl O)
  have h₂ := join_mono (le_refl U) hg
  have h₃ := join_mono he (le_refl G)
  have h₄ : L ≤ join U O := he.trans (le_join_left ..)
  refine (chargeAt_le_of_interval hξ hl hu hp hx).trans ?_
  refine (chargeAt_subadditive hξ hx ((le_join_left ..).trans h₃) h₂).trans (add_le_add ?_ ?_)
  · refine (chargeAt_subadditive hξ (hx.mono h₂ le_rfl) (le_join_left ..) h₃).trans
      (add_le_add ?_ le_rfl)
    exact chargeAt_le_of_interval hξ le_rfl (join_mono le_rfl hg) (hx.mono h₄ le_rfl)
      (hx.mono h₁ le_rfl)
  exact chargeAt_le_of_interval hξ (le_join_left ..) le_rfl (hx.mono h₂ le_rfl) hx

variable {D₁ D₂ D₃ E₁ E₂ E₃ Y₁ Y₂ Y₃ : VonNeumannAlgebra H}

/-- Bound the information gained by first adding X at P, with a test
in Q, by three ordinary information increments. -/
theorem three_sweeps (v : Vacuum ξ) (ha : Approximable X) (hp : Apart P X)
    (hy : Apart P Q) (hy' : Apart X Q)
    (hl : L ≤ P) (hu : join P Q ≤ join U O) (he : L ≤ U)
    (hg : G ≤ O) (hx : Apart (join U O) X)
    (h₁ : Covers L (join L O) X D₁ E₁ Y₁)
    (h₂ : Covers (join L G) (join U G) X D₂ E₂ Y₂)
    (h₃ : Covers U (join U O) X D₃ E₃ Y₃) :
    chargeAt ξ P (join P X) Q ≤ chargeAt ξ D₁ E₁ Y₁ +
      chargeAt ξ D₂ E₂ Y₂ + chargeAt ξ D₃ E₃ Y₃ := by
  refine (FiniteChain.info_le v.finite v.unit (adjoins ξ) ha hp.symm hy' hy).trans ?_
  refine (bracket v.unit hp hl hu he hg hx).trans ?_
  exact add_le_add (add_le_add (h₁.bound v (hp.mono hl le_rfl))
    (h₂.bound v (hx.mono (join_mono he hg) le_rfl))) (h₃.bound v (hx.mono (le_join_left ..) le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end
