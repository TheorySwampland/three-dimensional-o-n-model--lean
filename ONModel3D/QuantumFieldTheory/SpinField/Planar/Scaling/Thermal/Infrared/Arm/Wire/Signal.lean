module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Wire.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Wire.Cover
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard

/-! A first harmonic bound by the ratio of densities at the two radii.
The constant is independent of the temperature and scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Wire

open Critical Filter StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph)
open Length
open Length.Weak (left)
open Exclusion.Wall.Response.Vector

theorem harmonic (ht : Current.BoundedTwist) :
    ∃ B > (0:ℝ), ∀ β : ℝ, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi,
      ∀ l R : ℕ, 1 ≤ l → l ≤ R → ∀ᶠ N in atTop,
        signal (in_band hb).1.le l R N ≤ B * (Length.Weak.level β (64*R) / Length.Weak.level β l) := by
  obtain ⟨L,hL,K,M,hK,hM,hp⟩ := Length.Remote.peaks ht
  obtain ⟨H,hH,hr⟩ := Weak.remote_of_boundedTwist ht
  have hH' := zero_lt_one.trans_le hH
  obtain ⟨P,hP⟩ := exists_nat_gt (H^2 * slidingConstant)
  let u := max (max (4*L) 16) P
  have hu : 16 ≤ u := (le_max_right ..).trans (le_max_left ..)
  have hl' : 4*L ≤ u := (le_max_left ..).trans (le_max_left ..)
  have hc : H^2 * slidingConstant ≤ u := hP.le.trans (Nat.cast_le.mpr (le_max_right ..))
  let A := Weak.bound H K M u * 7^3 * H
  refine ⟨max 1 (Ring.patches 65 * A), by positivity, fun β hb l R hl hR => ?_⟩
  have hβ := in_band hb
  filter_upwards [eventually_ge_atTop (66*R), tested hp (by omega) hb hl hR] with N hN hv
  have each (j : Face.Index) :
      Ring.Patch.τ (freeGraph hβ.1.le (box N)) (Face.piece R N j) (left l N) ≤
        A * (Length.Weak.level β (64*R) / Length.Weak.level β l) :=
    face hr hH' hK.le hM hu hc hβ hl (by omega : 16*l ≤ 64*R) (by omega : 3*l ≤ N)
      (Face.far (hl.trans hR) N j) ((hv j).weaken hl')
  refine (cover hβ.1.le hl hR N).trans ((Finset.sum_le_sum (fun j _ => each j)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show (Fintype.card Face.Index : ℝ) = Ring.patches 65 from Ring.Face.card 65, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..)
    (div_pos (Weak.level_pos hβ (by omega)) (Weak.level_pos hβ hl)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Wire
end
