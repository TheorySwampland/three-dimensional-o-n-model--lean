module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Series
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Result

/-! One finite coefficient bound holds for every choice of the signs of the double labels, with the same ordinary source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe

open MeasureTheory Occupation
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q r w : I → ℝ} {a b x : I} {p n : I → ℕ}
    {T : Table I} {k m : ℕ}

open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (projection mean continuous_projection)
open StatisticalMechanics.LayerBridge.Capacity (mean_add mean_const_mul)
open Prediction hiding unit
open Projection
open scoped ComplexConjugate

open LeeYang.Truncation
variable {J : Type} [DecidableEq J] {S U : Finset J} {j : J}
    {Y : J → I} {L : (I → ℕ) → (I → ℕ) → ℝ}

theorem bounded [Nonempty I] (g : Graph I E) (hw : 0 ≤ w) (h : Legs q p n (2*m))
    (hm : 0 < m) :
    Bounded (2*m) (pack (power g w q)) (pack (tilted g w q p n)) := by
  obtain ⟨l,hl,hc,he⟩ := h
  have hh := inserted (LY.admits g q) (magnet_causal hw q) hc (by rw [hl];omega)
  have h0 : ∀ σ, tags 0 ([] : List (Beam I)) σ =
      (-Complex.I)^(2*0) * Clone.term q 0 0 (XY.points I σ) := fun _ => by simp [tags,Clone.term_zero]
  rw [section_eq _ _ _ he,section_eq _ _ _ h0,empty,hl] at hh
  have ht := hh.scale ((-1:ℝ)^m)
  simpa only [pow_zero,one_mul,← mul_assoc,← mul_pow,neg_mul_neg,one_pow] using ht

def signed (g : Graph I E) (w q : I → ℝ) (Y : J → I) (S U : Finset J) :=
  tilted g w q (doubled Y U) (doubled Y (S \ U))

theorem signed_bound [Nonempty I] (g : Graph I E) (hw : 0 ≤ w) (q : I → ℝ)
    (Y : J → I) (hs : S.Nonempty) (hu : U ⊆ S) :
    Bounded (2*S.card) (pack (power g w q)) (pack (signed g w q Y S U)) := by
  have hh := double_legs q Y (S \ U) U
  rw [← Nat.mul_add,Nat.add_comm,Finset.card_sdiff_add_card_eq_card hu] at hh
  exact bounded g hw hh (Finset.card_pos.mpr hs)

theorem mixed_signed (g : Graph I E) (w q : I → ℝ) (Y : J → I) (S : Finset J) (k : ℕ) :
    mixed g w k Y S q = (∑ U ∈ S.powerset, signed g w q Y S U k) / 2^S.card := by
  simp only [mixed,signs,zero_add,signed,tilted]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe
end
