module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix

/-! Transfer the Haar pressure and doubled-period cost to the same finite angular grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Matrix

open Filter
open scoped Topology Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] [DecidableEq X]

theorem budget (L : ℕ+) (f g : X → X) {P C δ ε : ℝ} (hε : 0 < ε)
    (hC : |(network L f g).value Finset.univ - P| ≤ C)
    (hT : 2*(network L f g).value Finset.univ - (network (2*L) f g).value Finset.univ ≤ δ) :
    ∀ᶠ n in atTop,
      |Real.log (Z n L f g) - P| ≤ C+ε ∧
      0 ≤ Real.log (Z n L f g) - L.val * Real.log ‖transfer n f g‖ ∧
      Real.log (Z n L f g) - L.val * Real.log ‖transfer n f g‖ ≤ δ+ε := by
  have hl (t : ℕ+) :
      Tendsto (fun n => Real.log (Z n t f g)) atTop (𝓝 ((network t f g).value Finset.univ)) :=
    (Real.continuousAt_log ((network t f g).partition_pos Finset.univ).ne').tendsto.comp
      (Z_tendsto t f g)
  have hc := ((hl L).sub_const P).abs.eventually_lt_const (hC.trans_lt (lt_add_of_pos_right C hε))
  have ht := (((hl L).const_mul 2).sub (hl (2*L))).eventually_lt_const
    (hT.trans_lt (lt_add_of_pos_right δ hε))
  filter_upwards [hc,ht] with n hnC hnT
  obtain ⟨ha,hb⟩ := log_bound n L f g
  rw [Real.log_div (Z_pos n L f g).ne' (pow_pos (transfer_norm_pos n f g) _).ne',
    Real.log_pow] at ha hb
  exact ⟨hnC.le,ha,hb.trans hnT.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Matrix
end
