module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Total

/-! Transfer powers for a supported reading on one thermal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Heat

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data block layer block_mono)
open Equator.Plane.Bridge (Config Row hit)
open Length (Band)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open scoped Topology InnerProductSpace

open Ultra Recover
open Light.Plane (rowOn)
open Light.Edge (eventually_row rowOn_dagger)

variable (β : Band)
  {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
  {i : ℕ} {B : Finset Sweep.Site} {X : operators Wave.Layer}

include hW in
set_option maxHeartbeats 1000000 in
theorem transfer_power_row (i : ℕ) (x : Whole β) (n : ℕ) :
    Tendsto (fun q : ℕ × ℕ =>
      ‖(transfer β (i, q) ^ n) (restrict β (i, q) x) -
        restrict β (i, q) ((step β ^ n) x)‖) W (𝓝 0) :=
  (transfer_power β (pure i) x n).comp (eventually_row hW i)

include hW in
set_option maxHeartbeats 1000000 in
/-- After any positive number of transfer steps, a supported reading converges
in norm to the corresponding returned whole-plane reading. -/
theorem power_reading_limit (hX : rowOn W X i B) (x : Whole β) (n : ℕ) :
    Tendsto (fun q : ℕ × ℕ =>
      ‖(transfer β (i, q) ^ (n + 1)) (X.val (i, q) (restrict β (i, q) x)) -
        restrict β (i, q) ((step β ^ (n + 1)) (rowWeak β W i X x))‖) W (𝓝 0) := by
  let A := step β
  let z := A (rowWeak β W i X x)
  let T (q : ℕ × ℕ) := transfer β (i, q)
  let R (q : ℕ × ℕ) := restrict β (i, q)
  have hu : Tendsto (fun q => ‖rowImage β X i x q - z‖) W (𝓝 0) := by
    have hz : Tendsto (rowImage β X i x) W (𝓝 z) := row_strong β hW hX x
    simpa only [sub_self, norm_zero] using
      (hz.sub (tendsto_const_nhds (x := z))).norm
  have hv := transfer_power_row β hW i z n
  have hsum : Tendsto (fun q : ℕ × ℕ => ‖rowImage β X i x q - z‖ +
      ‖(T q ^ n) (R q z) - R q ((A ^ n) z)‖) W (𝓝 0) := by
    simpa only [add_zero] using hu.add hv
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hsum
  have he : T q (X.val (i, q) (R q x)) = R q (rowImage β X i x q) := by
    rfl
  change ‖(T q ^ (n + 1)) (X.val (i, q) (R q x)) -
    R q ((A ^ (n + 1)) (rowWeak β W i X x))‖ ≤ _
  rw [pow_succ (T q), pow_succ A, mul_apply_eq_comp, mul_apply_eq_comp, he]
  have hT : ‖T q ^ n‖ ≤ 1 :=
    Energy.contract_pow (transfer_norm β (i, q)) n
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((T q ^ n) (R q z)) _).trans
    (add_le_add ?_ le_rfl)
  rw [← map_sub, ← map_sub]
  calc
    _ ≤ ‖R q (rowImage β X i x q - z)‖ :=
      ((T q ^ n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hT)
    _ ≤ _ := ((R q).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (restrict_bound β (i, q)))

include hW in
set_option maxHeartbeats 1000000 in
/-- The supported reading can also be preceded by an arbitrary fixed heat power. -/
theorem power_after_reading (hX : rowOn W X i B) (x : Whole β) (b l : ℕ) (hl : 0 < l) :
    Tendsto (fun q : ℕ × ℕ =>
      ‖(transfer β (i, q) ^ l)
          (X.val (i, q) ((transfer β (i, q) ^ b) (restrict β (i, q) x))) -
        restrict β (i, q) ((step β ^ l) (rowWeak β W i X ((step β ^ b) x)))‖)
      W (𝓝 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  let A := step β
  let z := (A ^ b) x
  let T (q : ℕ × ℕ) := transfer β (i, q)
  let R (q : ℕ × ℕ) := restrict β (i, q)
  obtain ⟨C, hC⟩ := X.property
  have ha := (transfer_power_row β hW i x b).const_mul |C|
  have hb := power_reading_limit β hW hX z n
  have hsum : Tendsto (fun q : ℕ × ℕ => |C| * ‖(T q ^ b) (R q x) - R q z‖ +
      ‖(T q ^ (n + 1)) (X.val (i, q) (R q z)) -
        R q ((A ^ (n + 1)) (rowWeak β W i X z))‖) W (𝓝 0) := by
    simpa only [mul_zero, add_zero] using ha.add hb
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hsum
  change ‖(T q ^ (n + 1)) (X.val (i, q) ((T q ^ b) (R q x))) -
    R q ((A ^ (n + 1)) (rowWeak β W i X z))‖ ≤ _
  have hT : ‖T q ^ (n + 1)‖ ≤ 1 :=
    Energy.contract_pow (transfer_norm β (i, q)) _
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((T q ^ (n + 1)) (X.val (i, q) (R q z))) _).trans
    (add_le_add ?_ le_rfl)
  rw [← map_sub, ← map_sub]
  calc
    _ ≤ ‖X.val (i, q) ((T q ^ b) (R q x) - R q z)‖ :=
      ((T q ^ (n + 1)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hT)
    _ ≤ _ := ((X.val (i, q)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hC (i, q)).trans (le_abs_self C)) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Heat
end
