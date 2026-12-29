module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Common
import Mathlib.Tactic.Ring

/-! The same active weight compares with every joint weight on the two physical pillows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open Balance Balance.Optimize
open Balance.Heat.Board.Pillow (Active)
open Pressure.Thermal.Pillow (alternate four gluing)
open Filter StatisticalMechanics
open _root_.Matrix
open scoped Classical

set_option synthInstance.maxSize 1024

private theorem enlarge_faces {I : Type} [Fintype I] [DecidableEq I]
    {P : Matrix (G I) (G I) ℝ} {K K' r s δ : ℝ} (hK : K ≤ K') (hr : 0 ≤ r)
    (h : Heat.Faces P K r s δ) : Heat.Faces P K' r s δ := by
  intro j
  obtain ⟨J,hJ,X,α,he,ha,hX,hα⟩ := h j
  exact ⟨J,hJ,X,α,he,ha,fun k => (hX k).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK hr)),hα⟩

private theorem unscale {I : Type} [Fintype I]
    (A B X Y U V : Matrix (G I) (G I) ℝ)
    {z w e : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hcost : Real.sqrt (((z⁻¹ • A) * X).trace * ((w⁻¹ • B) * Y).trace) ≤
      e * Real.sqrt (((z⁻¹ • A) * U).trace * ((w⁻¹ • B) * V).trace)) :
    Real.sqrt ((A * X).trace * (B * Y).trace) ≤ e * Real.sqrt ((A * U).trace * (B * V).trace) := by
  have scale (X Y : Matrix (G I) (G I) ℝ) :
      Real.sqrt (((z⁻¹ • A) * X).trace * ((w⁻¹ • B) * Y).trace) =
        Real.sqrt (z⁻¹ * w⁻¹) * Real.sqrt ((A * X).trace * (B * Y).trace) := by
    rw [← Real.sqrt_mul (mul_nonneg (inv_nonneg.mpr hz.le) (inv_nonneg.mpr hw.le))]
    congr 1
    simp only [Matrix.smul_mul,trace_smul,smul_eq_mul]
    ring
  rw [scale, scale, mul_left_comm e] at hcost
  exact (mul_le_mul_iff_of_pos_left (Real.sqrt_pos.2 (mul_pos (inv_pos.mpr hz) (inv_pos.mpr hw)))).mp hcost

set_option maxHeartbeats 800000 in
private theorem normalized_states (d a b c t : ℕ+) (L g n : ℕ) (htime : t.val = 2*L+2*g) :
    let P := Four.inside d a b c L g n t
    let Q := Four.outside d a b c L g n t
    P.PosSemidef ∧ Q.PosSemidef ∧ P.trace = 1 ∧ Q.trace = 1 := by
  let A := Stretch.inner d a b c L g n
  let B := Stretch.outer d a b c L g n
  let i := gluing (alternate d a) (alternate b c) four
  let o := gluing (alternate d a) (alternate b c) fourᶜ
  let z := Thermal.Matrix.Z n t (i.step 0) (i.step 1)
  let w := Thermal.Matrix.Z n t (o.step 0) (o.step 1)
  have hz : 0 < z := Thermal.Matrix.Z_pos ..
  have hw : 0 < w := Thermal.Matrix.Z_pos ..
  have hp : Four.inside d a b c L g n t = z⁻¹ • A := rfl
  have hq : Four.outside d a b c L g n t = w⁻¹ • B := rfl
  have hA : A = Four.inner d a b c L g n * (Four.inner d a b c L g n)ᵀ :=
    Stretch.inner_gram d a b c L g n
  have hB : B = Four.outer d a b c L g n * (Four.outer d a b c L g n)ᵀ :=
    Stretch.outer_gram d a b c L g n
  obtain ⟨htrA,htrB,_⟩ := Four.traces d a b c L g n t htime
  have hP : (Four.inside d a b c L g n t).PosSemidef := by
    rw [hp,hA]
    apply PosSemidef.smul _ (inv_nonneg.mpr hz.le)
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (Four.inner d a b c L g n)
  have hQ : (Four.outside d a b c L g n t).PosSemidef := by
    rw [hq,hB]
    apply PosSemidef.smul _ (inv_nonneg.mpr hw.le)
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (Four.outer d a b c L g n)
  have hP₁ : (Four.inside d a b c L g n t).trace = 1 := by
    rw [hp,hA,trace_smul,htrA]
    exact inv_mul_cancel₀ hz.ne'
  have hQ₁ : (Four.outside d a b c L g n t).trace = 1 := by
    rw [hq,hB,trace_smul,htrB]
    exact inv_mul_cancel₀ hw.ne'
  exact ⟨hP,hQ,hP₁,hQ₁⟩

set_option maxHeartbeats 800000 in
private theorem physical_cost (d a b c t : ℕ+) (L g n : ℕ)
    (h : Matrix (Active d L n) (Active d L n) ℝ)
    (J : Matrix (G (Active d L n)) (G (Active d L n)) ℝ) {e : ℝ}
    (hcost : let P := Four.inside d a b c L g n t
             let Q := Four.outside d a b c L g n t
             Real.sqrt (Optimize.price P h * Optimize.price Q h⁻¹) ≤
               e * Real.sqrt ((P * J).trace * (Q * J⁻¹).trace)) :
    let A := Stretch.inner d a b c L g n
    let B := Stretch.outer d a b c L g n
    Real.sqrt (Optimize.price A h * Optimize.price B h⁻¹) ≤
      e * Real.sqrt ((A * J).trace * (B * J⁻¹).trace) := by
  let i := gluing (alternate d a) (alternate b c) four
  let o := gluing (alternate d a) (alternate b c) fourᶜ
  have hz : 0 < Thermal.Matrix.Z n t (i.step 0) (i.step 1) := Thermal.Matrix.Z_pos ..
  have hw : 0 < Thermal.Matrix.Z n t (o.step 0) (o.step 1) := Thermal.Matrix.Z_pos ..
  exact unscale (I := Active d L n) (Stretch.inner d a b c L g n) (Stretch.outer d a b c L g n)
    (copies h) (copies h⁻¹) J J⁻¹ hz hw hcost

private theorem inv_eq_classical {I : Type} [Fintype I] (dec : DecidableEq I) (A : Matrix I I ℝ) :
    @Inv.inv _ (@Matrix.inv I ℝ _ dec _) A =
      @Inv.inv _ (@Matrix.inv I ℝ _ (Classical.typeDecidableEq I) _) A := by
  rw [Subsingleton.elim dec (Classical.typeDecidableEq I)]

set_option maxHeartbeats 1000000 in
theorem common {C ε K : ℝ} (hC : 0 < C) (hε : 0 < ε) (_hK : 0 ≤ K) :
    ∃ δ > (0:ℝ), ∃ s > (0:ℝ),
      ∀ᶠ R in Cylinder.Shape.widths, ∀ d a b c t : ℕ+,
        R ≤ d → d.val ≤ C*R.val → R ≤ a → a.val ≤ C*R.val →
        R ≤ b → b.val ≤ C*R.val → R ≤ c → c.val ≤ C*R.val →
        R ≤ t → t.val ≤ C*R.val →
        ∀ᶠ n in atTop, ∀ L g : ℕ, t.val = 2*L+2*g →
          Heat.Faces (Four.inside d a b c L g n t) K R.val s δ →
          Heat.Faces (Four.outside d a b c L g n t) K R.val s δ →
          let A := Stretch.inner d a b c L g n
          let B := Stretch.outer d a b c L g n
          ∃ h : Matrix (Active d L n) (Active d L n) ℝ, h.PosDef ∧
            ∀ J : Matrix (G (Active d L n)) (G (Active d L n)) ℝ, J.PosDef →
              Real.sqrt (Optimize.price A h * Optimize.price B h⁻¹) ≤
                Real.exp (ε*R.val) * Real.sqrt ((A * J).trace * (B * J⁻¹).trace) := by
  obtain ⟨K₀,hK₀,hF⟩ := Four.lower
  let M := K₀*C+1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (mul_nonneg hK₀ hC.le) zero_lt_one
  obtain ⟨s,hs,hcompare⟩ := compare_joint hε hM (le_max_right K (8*M))
  refine ⟨ε/680,div_pos hε (by norm_num),s,hs,?_⟩
  have hr : Tendsto (fun R : ℕ+ => (R.val : ℝ)) Cylinder.Shape.widths atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_PNat_val_atTop_atTop.mono_left Cylinder.Shape.widths_le)
  filter_upwards [hF hC zero_lt_one, hr.eventually hcompare] with R hR hcmp
    d a b c t hd hd' ha ha' hb hb' hc hc' ht ht'
  filter_upwards [hR d a b c t hd hd' ha ha' hb hb' hc hc' ht ht'] with n hF'
    L g htime hin hout
  obtain ⟨hP,hQ,hP₁,hQ₁⟩ := normalized_states d a b c t L g n htime
  have hfid : Real.exp (-(M*R.val)) ≤
      fidelity (Four.inside d a b c L g n t) (Four.outside d a b c L g n t) := by
    apply le_trans _ (hF' L g htime)
    apply Real.exp_le_exp.mpr
    have hk := mul_le_mul_of_nonneg_left ht' hK₀
    change -(M*(R.val : ℝ)) ≤ -(K₀*(t.val : ℝ))-1*(R.val : ℝ)
    unfold M
    nlinarith only [hk]
  obtain ⟨h,hh,hcost⟩ := hcmp (I := Active d L n)
    (P := Four.inside d a b c L g n t) (Q := Four.outside d a b c L g n t)
    hP hQ hP₁ hQ₁ hfid
    (enlarge_faces (le_max_left K (8*M)) (Nat.cast_nonneg _) hin)
    (enlarge_faces (le_max_left K (8*M)) (Nat.cast_nonneg _) hout)
  refine ⟨h, ?_, ?_⟩
  · exact positive (I := Active d L n) hh
  · intro J hJ
    apply physical_cost d a b c t L g n h J
    simpa only [inv_eq_classical] using hcost J hJ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
