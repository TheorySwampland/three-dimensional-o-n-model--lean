module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Actual.Ordinary
public import UniqueCFT.Entropy.Isolated.Test
public import UniqueCFT.Entropy.Pulse.Platform
public import UniqueCFT.Entropy.WordVacuum

/-! Chain comparisons for a slit. A spatial test can use the vacuum
interior exhaustion even when the information is evaluated in another
unit vector. Only the near side of duality is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x Ω : H} {A B C K L U X W P Q : VonNeumannAlgebra H} {ε : ℝ}


theorem Ordinary.charge (h : Ordinary x A B ε) (hx : ‖x‖ = 1) (P : VonNeumannAlgebra H) :
    chargeAt x P B A ≤ ENNReal.ofReal ε := by
  refine chargeAt_le fun F hf hF => ENNReal.ofReal_le_ofReal ?_
  exact (sub_le_self _ (mutual_nonneg hx F P)).trans (h F hf hF)

namespace Opening

theorem dual_test (v : Vacuum x) (w : Vacuum Ω) (hpq : P ≤ Q) (hq : Apart Q W)
    (ht : (spatialGain Ω).test W) :
    chargeAt x (cap Q W) (cap P W) W ≤ chargeAt x P Q W := by
  change Factor W ∨ Nonempty (Interior Ω W) at ht
  rcases ht with hf | hh
  · exact (v.recovery.factor_dual v.purity hf hpq hq).le
  obtain ⟨p⟩ := hh
  have hh := Transfers.tendsto (v.recovery.single p.matrix) p.matrix
    (cap_anti hpq W) (cap_apart P W)
  have hc := v.recovery.chain v.unit v.finite (adjoins x)
  exact le_of_tendsto hh (Filter.Eventually.of_forall fun n => Purifies.test_le v.purity hc
    (p.matrix.factor n) (p.matrix.subset n) (p.relative w.recovery w.modular n) hpq hq)

theorem flip (v : Vacuum x) (ha : Approximable A) (hb : Approximable B)
    (hau : Apart A U) (hab : Apart A B) (hub : Apart U B) :
    chargeAt x U (join U A) B = chargeAt x U (join U B) A :=
  FiniteChain.symmetric v.finite v.unit (adjoins x) ha hb hau hab hub

theorem switch (v : Vacuum x) (w : Vacuum Ω) (hp : Approximable P)
    (ht : (spatialGain Ω).test W)
    (hpu : Apart P U) (hpu' : Apart P X) (hpw : Apart P W)
    (huw : Apart U W) (hxw : Apart X W) (hux : Apart U X)
    (hc : cap (join X P) W ≤ U) :
    chargeAt x U (join U W) P ≤ chargeAt x X (join X W) P := by
  have hw := spatial_approximable ht
  rw [flip v hw hp huw.symm hpw.symm hpu.symm,flip v hw hp hxw.symm hpw.symm hpu'.symm]
  have hi : join U P ≤ cap X W :=
    (hux.join_left hpu').join_right (huw.join_left hpw)
  exact (chargeAt_le_of_interval v.unit hc hi huw (cap_apart X W)).trans
    (dual_test v w (le_join_left X P) (hxw.join_left hpw) ht)

theorem add_base (v : Vacuum x) (ha : Approximable A) (hb : Approximable B)
    (hu : Apart U (join A B)) (hw : Apart W (join A B)) (hab : Apart A B) :
    chargeAt x (join U W) (join (join U W) A) B ≤
      chargeAt x U (join U A) B + chargeAt x U (join U W) (join A B) := by
  have h₁ := (hu.join_left hw).mono le_rfl (le_join_left A B)
  have h₂ := (hu.join_left hw).mono le_rfl (le_join_right A B)
  have h₃ := h₂.join_left hab
  have hi : chargeAt x U (join (join U W) A) B =
      chargeAt x U (join U A) B + chargeAt x (join U A) (join (join U W) A) B :=
    (v.recovery.chain v.unit v.finite (adjoins x)).inclusion (le_join_left U A)
      (join_mono (le_join_left U W) le_rfl) h₃ hb
  refine (chargeAt_le_of_interval v.unit (le_join_left U W) le_rfl h₂ h₃).trans ?_
  rw [hi,v.recovery.split v.unit v.finite (adjoins x) (le_join_left U W) h₁ h₂ hab ha hb]
  exact add_le_add le_rfl (le_add_of_nonneg_left bot_le)

theorem include_side (v : Vacuum x) (hl : Approximable L) (hb : Approximable B)
    (hm : Apart (join K A) (join L B)) (hd : Apart L B) :
    chargeAt x (join K L) (join (join K L) A) B ≤ chargeAt x K (join K A) (join L B) := by
  have he : join (join K L) A = join (join K A) L := by
    rw [join_assoc,join_comm L A,← join_assoc]
  rw [he,v.recovery.split v.unit v.finite (adjoins x) (le_join_left K A)
    (hm.mono le_rfl (le_join_left L B)) (hm.mono le_rfl (le_join_right L B)) hd hl hb]
  exact le_add_of_nonneg_left bot_le

theorem split_bound (v : Vacuum x) (w : Vacuum Ω)
    (ha : Approximable A) (hb : Approximable B) (hl : Approximable L)
    (ht : (spatialGain Ω).test W)
    (hkl : Apart (join K A) (join L B))
    (hpu : Apart (join A B) (join K L)) (hpw : Apart (join A B) W)
    (hpx : Apart (join A B) X) (huw : Apart (join K L) W) (hux : Apart (join K L) X)
    (hxw : Apart X W) (hc : cap (join X (join A B)) W ≤ join K L)
    (hi : Ordinary x (join L B) (join K A) ε) :
    chargeAt x (join (join K L) W) (join (join (join K L) W) A) B ≤
      ENNReal.ofReal ε + chargeAt x X (join X W) (join A B) := by
  have hab := hkl.mono (le_join_right K A) (le_join_right L B)
  have hlb := hpu.symm.mono (le_join_right K L) (le_join_right A B)
  have hp := v.recovery.join_approximable ha hb hab
  refine (add_base v ha hb hpu.symm hpw.symm hab).trans (add_le_add ?_ ?_)
  · exact (include_side v hl hb hkl hlb).trans (hi.charge v.unit K)
  exact switch v w hp ht hpu hpx hpw huw hxw hux hc

end Opening
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
