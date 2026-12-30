module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Faces
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Common
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Common
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Lift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Pass the paired charge to one positive active face matrix, uniformly over the thermal band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row

open _root_.Matrix
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Joint
open Planar.Recovery.Plane.Pressure.Thermal.Joint (length)
open Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four)
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow (Active surface innerLabels outerLabels)
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (gluing)
open Planar.Recovery.Plane.Pressure.Thermal.Joint (length_alternate pairing ports)
open Filter StatisticalMechanics

set_option synthInstance.maxSize 1024

open Optimize

set_option maxHeartbeats 800000 in
private theorem normalized_states (d a b c t : ℕ+) (L g n : ℕ) (htime : t.val = 2*L+2*g) :
    let P := Four.inside β d a b c L g n t
    let Q := Four.outside β d a b c L g n t
    P.PosSemidef ∧ Q.PosSemidef ∧ P.trace = 1 ∧ Q.trace = 1 := by
  let A := Stretch.inner β d a b c L g n
  let B := Stretch.outer β d a b c L g n
  let i := gluing (alternate d a) (alternate b c) four
  let o := gluing (alternate d a) (alternate b c) fourᶜ
  let z := Periodic.Z β n t (i.step 0) (i.step 1)
  let w := Periodic.Z β n t (o.step 0) (o.step 1)
  have hz : 0 < z := Periodic.Z_pos ..
  have hw : 0 < w := Periodic.Z_pos ..
  have hp : Four.inside β d a b c L g n t = z⁻¹ • A := rfl
  have hq : Four.outside β d a b c L g n t = w⁻¹ • B := rfl
  have hA : A = Four.inner β d a b c L g n * (Four.inner β d a b c L g n)ᵀ :=
    Stretch.inner_gram β d a b c L g n
  have hB : B = Four.outer β d a b c L g n * (Four.outer β d a b c L g n)ᵀ :=
    Stretch.outer_gram β d a b c L g n
  obtain ⟨htrA,htrB,_⟩ := Four.traces β d a b c L g n t htime
  have hP : (Four.inside β d a b c L g n t).PosSemidef := by
    rw [hp,hA]
    apply PosSemidef.smul _ (inv_nonneg.mpr hz.le)
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (Four.inner β d a b c L g n)
  have hQ : (Four.outside β d a b c L g n t).PosSemidef := by
    rw [hq,hB]
    apply PosSemidef.smul _ (inv_nonneg.mpr hw.le)
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (Four.outer β d a b c L g n)
  have hP₁ : (Four.inside β d a b c L g n t).trace = 1 := by
    rw [hp,hA,trace_smul,htrA]
    exact inv_mul_cancel₀ hz.ne'
  have hQ₁ : (Four.outside β d a b c L g n t).trace = 1 := by
    rw [hq,hB,trace_smul,htrB]
    exact inv_mul_cancel₀ hw.ne'
  exact ⟨hP,hQ,hP₁,hQ₁⟩

set_option maxHeartbeats 800000 in
private theorem physical_cost (d a b c t : ℕ+) (L g n : ℕ)
    (h : Matrix (Active d L n) (Active d L n) ℝ)
    (J : Matrix (G (Active d L n)) (G (Active d L n)) ℝ) {e : ℝ}
    (hcost : let P := Four.inside β d a b c L g n t
             let Q := Four.outside β d a b c L g n t
             Real.sqrt (Optimize.price P h * Optimize.price Q h⁻¹) ≤
               e * Real.sqrt ((P * J).trace * (Q * J⁻¹).trace)) :
    let A := Stretch.inner β d a b c L g n
    let B := Stretch.outer β d a b c L g n
    Real.sqrt (Optimize.price A h * Optimize.price B h⁻¹) ≤
      e * Real.sqrt ((A * J).trace * (B * J⁻¹).trace) := by
  let i := gluing (alternate d a) (alternate b c) four
  let o := gluing (alternate d a) (alternate b c) fourᶜ
  have hz : 0 < Periodic.Z β n t (i.step 0) (i.step 1) := Periodic.Z_pos ..
  have hw : 0 < Periodic.Z β n t (o.step 0) (o.step 1) := Periodic.Z_pos ..
  exact unscale (I := Active d L n) (Stretch.inner β d a b c L g n) (Stretch.outer β d a b c L g n)
    (copies h) (copies h⁻¹) J J⁻¹ hz hw hcost

set_option maxHeartbeats 1000000 in
theorem common {C ε K : ℝ} (hC : 0 < C) (hε : 0 < ε) (_hK : 0 ≤ K) :
    ∃ δ > (0:ℝ), ∃ s > (0:ℝ),
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (d a b c t : ℕ+),
        R ≤ d → d.val ≤ C*R.val → R ≤ a → a.val ≤ C*R.val →
        R ≤ b → b.val ≤ C*R.val → R ≤ c → c.val ≤ C*R.val →
        R ≤ t → t.val ≤ C*R.val →
        ∀ᶠ n in atTop, ∀ L g : ℕ, t.val = 2*L+2*g →
          Heat.Faces (Four.inside β d a b c L g n t) K R.val s δ →
          Heat.Faces (Four.outside β d a b c L g n t) K R.val s δ →
          let A := Stretch.inner β d a b c L g n
          let B := Stretch.outer β d a b c L g n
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
    β d a b c t hd hd' ha ha' hb hb' hc hc' ht ht'
  filter_upwards [hR β d a b c t hd hd' ha ha' hb hb' hc hc' ht ht'] with n hF'
    L g htime hin hout
  obtain ⟨hP,hQ,hP₁,hQ₁⟩ := normalized_states β d a b c t L g n htime
  have hfid : Real.exp (-(M*R.val)) ≤
      fidelity (Four.inside β d a b c L g n t) (Four.outside β d a b c L g n t) := by
    apply le_trans _ (hF' L g htime)
    apply Real.exp_le_exp.mpr
    have hk := mul_le_mul_of_nonneg_left ht' hK₀
    change -(M*(R.val : ℝ)) ≤ -(K₀*(t.val : ℝ))-1*(R.val : ℝ)
    unfold M
    nlinarith only [hk]
  obtain ⟨h,hh,hcost⟩ := hcmp (I := Active d L n)
    (P := Four.inside β d a b c L g n t) (Q := Four.outside β d a b c L g n t)
    hP hQ hP₁ hQ₁ hfid
    (enlarge_faces (le_max_left K (8*M)) (Nat.cast_nonneg _) hin)
    (enlarge_faces (le_max_left K (8*M)) (Nat.cast_nonneg _) hout)
  refine ⟨h, ?_, ?_⟩
  · exact positive (I := Active d L n) hh
  · intro J hJ
    apply physical_cost β d a b c t L g n h J
    simpa only [inv_eq_classical] using hcost J hJ

set_option synthInstance.maxSize 2048

set_option maxHeartbeats 800000 in
private theorem costs_nonneg (d a b c : ℕ+) (L g n : ℕ)
    {h : Matrix (Active d L n) (Active d L n) ℝ} (hh : h.PosDef) :
    0 ≤ Balance.Optimize.price (Stretch.inner β d a b c L g n) h *
      Balance.Optimize.price (Stretch.outer β d a b c L g n) h⁻¹ := by
  rw [Stretch.inner_gram,Stretch.outer_gram]
  exact mul_nonneg
    (price_nonneg (I := Active d L n) (Four.inner β d a b c L g n) hh.posSemidef)
    (price_nonneg (I := Active d L n) (Four.outer β d a b c L g n) hh.inv.posSemidef)

set_option maxHeartbeats 1000000 in
theorem lift {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (d a b c t : ℕ+) (L g : ℕ),
      R ≤ d → d.val ≤ C*R.val → R ≤ a → a.val ≤ C*R.val →
      R ≤ b → b.val ≤ C*R.val → R ≤ c → c.val ≤ C*R.val →
      R ≤ t → t.val ≤ C*R.val →
      8 ∣ d.val → 8 ∣ a.val → 8 ∣ b.val → 8 ∣ c.val →
      t.val = 2*L+2*g → R.val ≤ L → R.val ≤ g →
        ∀ᶠ n in atTop, ∀ w : ℝ, Paid β n d a b c L g w →
          ∃ h : Matrix (Active d L n) (Active d L n) ℝ, h.PosDef ∧
            let P := Balance.Optimize.price (Stretch.inner β d a b c L g n) h
            let Q := Balance.Optimize.price (Stretch.outer β d a b c L g n) h⁻¹
            0 ≤ P*Q ∧ Real.sqrt (P*Q) ≤ Real.exp (ε*R.val)*w := by
  obtain ⟨K,hK,hfaces⟩ := Strip.Board.Pillow.faces hC
  obtain ⟨δ,hδ,s,hs,hcommon⟩ := common hC hε hK
  filter_upwards [hcommon,hfaces hδ hs] with R hR hf β d a b c t L g
    hd hd' ha ha' hb hb' hc hc' ht ht' hdivD hdivA hdivB hdivC htime hL hg
  filter_upwards [hR β d a b c t hd hd' ha ha' hb hb' hc hc' ht ht',
    hf β d a b c t L g hd hd' ha ha' hb hb' hc hc' ht ht' hdivD hdivA hdivB hdivC htime hL hg]
    with n hcost hmode
  intro w hpaid
  obtain ⟨J,hJ,hbound⟩ := hpaid
  obtain ⟨h,hh,hcompare⟩ := hcost L g htime hmode.1 hmode.2
  exact ⟨h,hh,costs_nonneg β d a b c L g n hh,
    (hcompare J hJ).trans (mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row
end
