module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Cut
import Mathlib.Tactic.Linarith

/-! Reinstating the slit changes the conditional charge by at most
the information between the slit and the union of both arms.
Finiteness at the uncut base follows from the same comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {Ω : H} {A T P W : VonNeumannAlgebra H} {ε : ℝ}

private theorem additive {a b c d : ℝ≥0∞}
    (hb : b ≠ ⊤) (hε : 0 ≤ ε) (hc : c ≤ ENNReal.ofReal ε) (hd : d ≤ ENNReal.ofReal ε)
    (he : c+a = b+d) : a ≠ ⊤ ∧ |a.toReal-b.toReal| ≤ ε := by
  have hc' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc
  have hd' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd
  have ha := (ENNReal.add_ne_top.mp (he.symm ▸ ENNReal.add_ne_top.mpr ⟨hb,hd'⟩)).2
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hc' ha,ENNReal.toReal_add hb hd'] at hr
  have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
  have h₂ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  rw [ENNReal.toReal_ofReal hε] at h₁ h₂
  exact ⟨ha,abs_le.mpr ⟨by linarith only [hr,h₁,ENNReal.toReal_nonneg (a := d)],
    by linarith only [hr,h₂,ENNReal.toReal_nonneg (a := c)]⟩⟩

theorem error (hΩ : ‖Ω‖ = 1)
    (hp : Approximable P) (hw : Approximable W) (ha : Approximable A) (ht : Approximable T)
    (hpw : Apart P W) (hpa : Apart P A) (hpt : Apart P T)
    (haw : Apart A W) (htw : Apart T W) (hat : Apart A T)
    (hb : chargeAt Ω P (join P A) T ≠ ⊤) (hε : 0 ≤ ε)
    (he : chargeAt Ω P (join P (join A T)) W ≤ ENNReal.ofReal ε) :
    chargeAt Ω (join P W) (join (join P W) A) T ≠ ⊤ ∧
    |(chargeAt Ω (join P W) (join (join P W) A) T).toReal -
      (chargeAt Ω P (join P A) T).toReal| ≤ ε := by
  have : Nontrivial H := ⟨Ω,0,by intro h; simp [h] at hΩ⟩
  have h₀ := hp.arm_split hΩ ha hw ht hpa hpw hpt haw hat htw.symm
  have h₁ := hp.arm_split hΩ ha ht hw hpa hpt hpw hat haw htw
  rw [join_comm W T] at h₀
  refine additive hb hε ?_ ?_ (h₀.symm.trans h₁)
  · rw [hp.symmetry hΩ ha hw hpa hpw haw]
    rw [hp.symmetry hΩ (ha.join_of_apart ht hat) hw (hpa.join_right hpt) hpw
      (haw.join_left htw)] at he
    exact (chargeAt_mono _ _ _ (le_join_left ..)).trans he
  rw [(hp.join_of_apart ht hpt).symmetry hΩ ha hw
    (hpa.join_left hat.symm) (hpw.join_left htw) haw]
  rw [hp.symmetry hΩ (ha.join_of_apart ht hat) hw (hpa.join_right hpt) hpw
    (haw.join_left htw),join_comm A T,hp.arm_split hΩ hw ht ha hpw hpt hpa htw.symm
      haw.symm hat.symm] at he
  exact (le_add_self).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
