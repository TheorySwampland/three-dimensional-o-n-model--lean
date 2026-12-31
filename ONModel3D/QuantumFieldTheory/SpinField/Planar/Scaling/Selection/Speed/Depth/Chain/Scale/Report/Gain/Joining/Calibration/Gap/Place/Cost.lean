module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Place.Attach

/-! The shrinkage charge and the spectral weight depend on the
difference of the two bin indices. Over an occupied batch this is
bounded by a fixed multiple of the number of attached children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Network.Flow Finset
open Network.Flow.Slot (Mass)
open Letter.Period.Magnetic.Placement (loss loss_nonneg)
open Letter.Period.Magnetic.Report (tile mesh_pos)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {κ : Type} {F : Frame κ} {m M N n a c L : ℕ} {u ρ : ℝ}

def fee (F : Frame κ) (η : Wide) (ρ : ℝ) (L : ℕ) :=
  Real.exp η.val * (ρ * F.ratio.val^(loss F η.val))^L

namespace Fan

variable (Y : Fan F m M N n u) {s : Finset (Fin n)}
    (hs : Span Y.bin M N a c s) (hk : Y.k ∉ s) (ha : a ≤ M)
    (η : Wide) (hA : 1 ≤ F.protect) (V : Fin n → Mass F u)

def attached (i : Fin n) := ‖V i‖ * (tile F m (Y.depth i)).val^(-loss F η.val)

theorem attached_nonneg (i : Fin n) : 0 ≤ Y.attached η V i :=
  mul_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos (tile F _ _).property _).le

theorem root_ratio (hac : a ≤ c) :
    (Y.ratio a c Y.k).val = (F.ratio.val^(c-a))⁻¹ := by
  have hw := mesh_pos m
  have hp : 0 < F.ratio.val := F.ratio.property
  change (F.ratio.val^(Y.level a Y.k) / (width m:ℝ)) /
    (F.ratio.val^c/(width m:ℝ)) = _
  rw [level,ite_eq_left rfl,show F.ratio.val^c = F.ratio.val^a * F.ratio.val^(c-a)
    by rw [← pow_add,Nat.add_sub_of_le hac]]
  field_simp

theorem root_fee (hac : a ≤ c) :
    ρ^c * Real.exp η.val * (Y.ratio a c Y.k).val^(-loss F η.val) =
      fee F η ρ (c-a) * ρ^a := by
  have hp : 0 < F.ratio.val := F.ratio.property
  rw [Y.root_ratio hac,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv,
    ← Real.rpow_natCast_mul hp.le,mul_comm _ (loss F η.val),Real.rpow_mul_natCast hp.le]
  rw [fee,mul_pow,show ρ^c = ρ^a * ρ^(c-a) by rw [← pow_add,Nat.add_sub_of_le hac]]
  ring

theorem weighted (hρ : 1 ≤ ρ) (x : Mass F u) :
    ρ^c * ‖Y.attach hs hk ha η hA V x‖ ≤
      (fee F η ρ (c-a) * ∏ i ∈ s, Y.attached η V i) * (ρ^a * ‖x‖) := by
  have := zero_le_one.trans hρ
  refine (mul_le_mul_of_nonneg_left (Y.attach_price hs hk ha η hA V x)
    (by positivity : 0 ≤ ρ^c)).trans_eq ?_
  simp only [attached]
  rw [show ρ^c * (Real.exp η.val * ((Y.ratio a c Y.k).val^(-loss F η.val) * ‖x‖ *
      ∏ i ∈ s, ‖V i‖ * (tile F m (Y.depth i)).val^(-loss F η.val))) =
    (ρ^c * Real.exp η.val * (Y.ratio a c Y.k).val^(-loss F η.val)) * ‖x‖ *
      ∏ i ∈ s, ‖V i‖ * (tile F m (Y.depth i)).val^(-loss F η.val) by ring,
    Y.root_fee η hs.mono]
  ring

end Fan

theorem fee_one (hB : 1 ≤ F.ratio.val) (η : Wide) (hρ : 1 ≤ ρ) (L : ℕ) :
    1 ≤ fee F η ρ L :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp η.nonneg) (one_le_pow₀
    (one_le_mul_of_one_le_of_one_le hρ (Real.one_le_rpow hB (loss_nonneg F η.nonneg))))

theorem fee_le (hB : 1 ≤ F.ratio.val) (η : Wide) (hρ : 1 ≤ ρ)
    {k : ℕ} (hk : 0 < k) (h : c-a ≤ L*k) : fee F η ρ (c-a) ≤ (fee F η ρ L)^k := by
  have hx := one_le_mul_of_one_le_of_one_le hρ (Real.one_le_rpow hB (loss_nonneg F η.nonneg))
  rw [fee,fee,mul_pow (Real.exp η.val),← pow_mul]
  exact mul_le_mul (le_self_pow₀ (Real.one_le_exp η.nonneg) hk.ne') (pow_le_pow_right₀ hx h)
    (zero_le_one.trans (one_le_pow₀ hx)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
