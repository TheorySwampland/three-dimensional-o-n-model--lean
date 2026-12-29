module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Core
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Total

/-! # Positive heat powers of fixed-row readings -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Heat

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy Ultra
open Light.Plane
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open scoped Topology

attribute [local irreducible] Light.Plane.restrict

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
  {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
  {i : ℕ} {B : Finset Sweep.Site} {X : operators Wave.Layer}

include hW in
theorem transfer_power_row (i : ℕ) (x : Whole ν) (n : ℕ) :
    Tendsto (fun q : ℕ × ℕ =>
      ‖(transfer (step hν) (i, q) ^ n) (restrict ν (i, q) x) -
        restrict ν (i, q) ((step hν ^ n) x)‖) W (𝓝 0) :=
  (Plane.transfer_power hν (step_norm hν) (pure i) x n).comp (eventually_row hW i)

include hW in
/-- After any positive number of transfer steps, a supported reading converges
in norm to the corresponding returned whole-plane reading. -/
theorem power_reading_limit (hX : rowOn W X i B) (x : Whole ν) (n : ℕ) :
    Tendsto (fun q : ℕ × ℕ =>
      ‖(transfer (step hν) (i, q) ^ (n + 1)) (X.val (i, q) (restrict ν (i, q) x)) -
        restrict ν (i, q) ((step hν ^ (n + 1)) (rowWeak ν W i X x))‖) W (𝓝 0) := by
  let A := step hν
  let z := A (rowWeak ν W i X x)
  let T (q : ℕ × ℕ) := transfer A (i, q)
  let R (q : ℕ × ℕ) := restrict ν (i, q)
  have hu : Tendsto (fun q => ‖rowImage hν X i x q - z‖) W (𝓝 0) := by
    have hz : Tendsto (rowImage hν X i x) W (𝓝 z) := Plane.row_strong hν hW hX x
    simpa only [sub_self, norm_zero] using
      (hz.sub (tendsto_const_nhds (x := z))).norm
  have hv := transfer_power_row hν hW i z n
  have hsum : Tendsto (fun q : ℕ × ℕ => ‖rowImage hν X i x q - z‖ +
      ‖(T q ^ n) (R q z) - R q ((A ^ n) z)‖) W (𝓝 0) := by
    simpa only [add_zero] using hu.add hv
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hsum
  have he : T q (X.val (i, q) (R q x)) = R q (rowImage hν X i x q) := by
    exact transfer_apply A (i, q) (X.val (i, q) (R q x))
  change ‖(T q ^ (n + 1)) (X.val (i, q) (R q x)) -
    R q ((A ^ (n + 1)) (rowWeak ν W i X x))‖ ≤ _
  rw [pow_succ (T q), pow_succ A, mul_apply_eq_comp, mul_apply_eq_comp, he]
  have hT : ‖T q ^ n‖ ≤ 1 :=
    Energy.contract_pow ((transfer_norm _ _).trans (step_norm hν)) n
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((T q ^ n) (R q z)) _).trans
    (add_le_add ?_ le_rfl)
  rw [← map_sub, ← map_sub]
  calc
    _ ≤ ‖R q (rowImage hν X i x q - z)‖ :=
      ((T q ^ n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hT)
    _ ≤ _ := ((R q).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (restrict_bound ν (i, q)))

include hW in
/-- The supported reading can also be preceded by an arbitrary fixed heat power. -/
theorem power_after_reading (hX : rowOn W X i B) (x : Whole ν) (b l : ℕ) (hl : 0 < l) :
    Tendsto (fun q : ℕ × ℕ =>
      ‖(transfer (step hν) (i, q) ^ l)
          (X.val (i, q) ((transfer (step hν) (i, q) ^ b) (restrict ν (i, q) x))) -
        restrict ν (i, q) ((step hν ^ l) (rowWeak ν W i X ((step hν ^ b) x)))‖)
      W (𝓝 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  let A := step hν
  let z := (A ^ b) x
  let T (q : ℕ × ℕ) := transfer A (i, q)
  let R (q : ℕ × ℕ) := restrict ν (i, q)
  obtain ⟨C, hC⟩ := X.property
  have ha := (transfer_power_row hν hW i x b).const_mul |C|
  have hb := power_reading_limit hν hW hX z n
  have hsum : Tendsto (fun q : ℕ × ℕ => |C| * ‖(T q ^ b) (R q x) - R q z‖ +
      ‖(T q ^ (n + 1)) (X.val (i, q) (R q z)) -
        R q ((A ^ (n + 1)) (rowWeak ν W i X z))‖) W (𝓝 0) := by
    simpa only [mul_zero, add_zero] using ha.add hb
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hsum
  change ‖(T q ^ (n + 1)) (X.val (i, q) ((T q ^ b) (R q x))) -
    R q ((A ^ (n + 1)) (rowWeak ν W i X z))‖ ≤ _
  have hT : ‖T q ^ (n + 1)‖ ≤ 1 :=
    Energy.contract_pow ((transfer_norm _ _).trans (step_norm hν)) _
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((T q ^ (n + 1)) (X.val (i, q) (R q z))) _).trans
    (add_le_add ?_ le_rfl)
  rw [← map_sub, ← map_sub]
  calc
    _ ≤ ‖X.val (i, q) ((T q ^ b) (R q x) - R q z)‖ :=
      ((T q ^ (n + 1)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hT)
    _ ≤ _ := ((X.val (i, q)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hC (i, q)).trans (le_abs_self C)) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Heat
end
