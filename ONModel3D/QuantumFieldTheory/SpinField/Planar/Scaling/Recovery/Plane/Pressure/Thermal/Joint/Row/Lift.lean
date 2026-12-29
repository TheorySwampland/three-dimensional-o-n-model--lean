module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Tangent

/-! The heat expansions convert a paid joint weight to one physical active weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open Balance.Heat.Board.Pillow (Active faces)
open Balance.Optimize (G copies_nonneg)
open StatisticalMechanics.FixedCenter.Five.Linear (trace_mul_nonneg)
open _root_.Matrix
open Filter StatisticalMechanics
open scoped Classical MatrixOrder

set_option synthInstance.maxSize 2048

private theorem price_nonneg {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
    (U : Matrix (G I) X ℝ) {h : Matrix I I ℝ} (hh : h.PosSemidef) :
    0 ≤ Balance.Optimize.price (U * Uᵀ) h := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact trace_mul_nonneg (posSemidef_self_mul_conjTranspose U) (copies_nonneg hh.nonneg).posSemidef

set_option maxHeartbeats 800000 in
private theorem costs_nonneg (d a b c : ℕ+) (L g n : ℕ)
    {h : Matrix (Active d L n) (Active d L n) ℝ} (hh : h.PosDef) :
    0 ≤ Balance.Optimize.price (Stretch.inner d a b c L g n) h *
      Balance.Optimize.price (Stretch.outer d a b c L g n) h⁻¹ := by
  rw [Stretch.inner_gram,Stretch.outer_gram]
  exact mul_nonneg
    (price_nonneg (I := Active d L n) (Four.inner d a b c L g n) hh.posSemidef)
    (price_nonneg (I := Active d L n) (Four.outer d a b c L g n) hh.inv.posSemidef)

set_option maxHeartbeats 1000000 in
theorem lift {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (d a b c t : ℕ+) (L g : ℕ),
      R ≤ d → d.val ≤ C*R.val → R ≤ a → a.val ≤ C*R.val →
      R ≤ b → b.val ≤ C*R.val → R ≤ c → c.val ≤ C*R.val →
      R ≤ t → t.val ≤ C*R.val →
      8 ∣ d.val → 8 ∣ a.val → 8 ∣ b.val → 8 ∣ c.val →
      t.val = 2*L+2*g → R.val ≤ L → R.val ≤ g →
        ∀ᶠ n in atTop, ∀ w : ℝ, Paid n d a b c L g w →
          ∃ h : Matrix (Active d L n) (Active d L n) ℝ, h.PosDef ∧
            let P := Balance.Optimize.price (Stretch.inner d a b c L g n) h
            let Q := Balance.Optimize.price (Stretch.outer d a b c L g n) h⁻¹
            0 ≤ P*Q ∧ Real.sqrt (P*Q) ≤ Real.exp (ε*R.val)*w := by
  obtain ⟨K,hK,hfaces⟩ := faces hC
  obtain ⟨δ,hδ,s,hs,hcommon⟩ := common hC hε hK
  filter_upwards [hcommon,hfaces hδ hs] with R hR hf d a b c t L g
    hd hd' ha ha' hb hb' hc hc' ht ht' hdivD hdivA hdivB hdivC htime hL hg
  filter_upwards [hR d a b c t hd hd' ha ha' hb hb' hc hc' ht ht',
    hf d a b c t L g hd hd' ha ha' hb hb' hc hc' ht ht' hdivD hdivA hdivB hdivC htime hL hg]
    with n hcost hmode
  intro w hpaid
  obtain ⟨J,hJ,hbound⟩ := hpaid
  obtain ⟨h,hh,hcompare⟩ := hcost L g htime hmode.1 hmode.2
  exact ⟨h,hh,costs_nonneg d a b c L g n hh,
    (hcompare J hJ).trans (mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
