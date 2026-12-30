module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.End
import Mathlib.Tactic.Linarith

/-! Two chain comparisons at a common chord. During the forward
motion the counter-moving part of the condition can be given to the
remote observer. Deleting the two short tips first leaves one charge
for both of them. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Strong.Opening
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x Ω : H} {U N R D X Y Z P Q A B : VonNeumannAlgebra H} {C : ℝ}

theorem extend (v : Vacuum x) (hy : Approximable Y) (hz : Approximable Z)
    (hn : N ≤ D) (hd : join D X ≤ join N Z)
    (hnz : Apart R Z) (hny : Apart N Y) (hy' : Y ≤ R) (hn' : N ≤ R) :
    chargeAt x D (join D X) Y ≤ chargeAt x N R Z := by
  have hc := hnz.symm.mono le_rfl hy'
  have hq := hny.join_left hc
  have h₁ := chargeAt_le_of_interval v.unit hn hd
    (hq.mono ((le_join_left D X).trans hd) le_rfl) hq
  rw [Strong.Opening.flip v hz hy (hnz.mono hn' le_rfl).symm hc hny] at h₁
  exact h₁.trans (chargeAt_le_of_interval v.unit le_rfl (join_le.mpr ⟨hn',hy'⟩)
    (hnz.mono hn' le_rfl) hnz)

theorem remove_tips (v : Vacuum x) (hy : Approximable Y)
    (hl : U ≤ D) (hu : join D X ≤ Q) (hm : join U X ≤ Q) (hq : Apart Q Y) :
    chargeAt x D (join D X) Y ≤
      chargeAt x U (join U X) Y + chargeAt x (join U X) Q Y := by
  rw [← chain v hy (le_join_left U X) hm hq]
  exact chargeAt_le_of_interval v.unit hl hu
    (hq.mono ((le_join_left D X).trans hu) le_rfl) hq

theorem increment (v : Vacuum x) (hz : Approximable Z)
    (hu : U ≤ N) (hn : N ≤ R) (hr : Apart R Z)
    (hf : chargeAt x U R Z ≠ ⊤) :
    chargeAt x N R Z =
      ENNReal.ofReal ((chargeAt x U R Z).toReal - (chargeAt x U N Z).toReal) := by
  have he := chain v hz hu hn hr
  rw [he] at hf ⊢
  obtain ⟨hl,hr'⟩ := ENNReal.add_ne_top.mp hf
  rw [ENNReal.toReal_add hl hr',add_sub_cancel_left,ENNReal.ofReal_toReal hr']

theorem complete_tip (v : Vacuum x) (hz : Approximable Z)
    (ha : Approximable A) (hb : Approximable B) (hn : N ≤ D)
    (hu : join D A ≤ join N B) (hd : Apart D A)
    (hb' : Apart N B) (hz' : Apart (join N B) Z) :
    chargeAt x D (join D Z) A ≤ chargeAt x N (join N Z) B := by
  have hh := hz'.mono hu le_rfl
  rw [Strong.Opening.flip v hz ha (hh.mono (le_join_left _ _) le_rfl).symm
    (hh.mono (le_join_right _ _) le_rfl).symm hd,
    Strong.Opening.flip v hz hb (hz'.mono (le_join_left _ _) le_rfl).symm
      (hz'.mono (le_join_right _ _) le_rfl).symm hb']
  exact chargeAt_le_of_interval v.unit hn hu (hh.mono (le_join_left _ _) le_rfl) hz'

theorem reverse_tip (v : Vacuum x) (g : Vacuum Ω)
    (ht : (spatialGain Ω).test B)
    (hc : cap (join X Z) B ≤ N) (hN : join N Z ≤ cap X B)
    (hn : Apart N B) (hb : Apart (join X Z) B) :
    chargeAt x N (join N Z) B ≤ chargeAt x X (join X Z) B :=
  (chargeAt_le_of_interval v.unit hc hN hn (cap_apart _ _)).trans
    (dual_test v g (le_join_left X Z) hb ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
