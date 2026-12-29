module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Emission
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A primary at any energy up to three has every finite moment. The
bounded approximation of the original cubic argument still applies,
because a smaller amplitude is only cheaper. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config radius)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Plane (chamber remote chamber_mem remote_mem)
open Stress.Insertion.Radial (Eigen Lowest UnitRadius)
open Annulus.Symmetry (fixedEigen mem_eigen)
open Annulus.Symmetry.Physical.Translation (shift)
open Recovery.Strong.Magnetic (info_mono)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (raw)
open Current.Lattice.Unique (Within disk_clear)
open Recovery.Layer.Match.Sphere (rev)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    {z : space Q Δ} {p : ℕ}
local notation "G" => magneticExtension (normalizedKernel Q)

theorem realize_low (hd : d ≤ 3) (hz : Eigen G Δ d z) (hp : 2 ≤ p) :
    MemLp (realize s h z) p (normalizedLaw Q).toMeasure := by
  have he : d ≤ ((3+3*p:ℕ):ℝ) :=
    hd.trans (by exact_mod_cast Nat.le_add_right 3 (3*p))
  obtain ⟨F,hF,ho⟩ := prepare s h z (Stress.Insertion.Radial.band_mono he hz.band)
  obtain ⟨B,hB⟩ := hF
  let y := Radial.inward s 0 unit F
  let C := max ‖y-z‖ B
  let a := fun n : ℕ => ((ratio n).val^d)⁻¹
  have hr (n : ℕ) : (ratio n).val ≤ 1 := (ratio_unit n).2
  have ha₀ (n : ℕ) : 0 < a n := inv_pos.mpr (Real.rpow_pos_of_pos (ratio n).property d)
  have ha (n : ℕ) : a n ≤ ((2:ℝ)^3)^n := by
    refine (low_price hd (hr n)).trans_eq ?_
    exact (eq_inv_of_mul_eq_one_left (ratio_cancel n)).symm
  let Y := fun n : ℕ => a n • realize s h (Stress.Insertion.Radial.flow G Δ (ratio n).val y)
  refine interpolation hp (Y := Y) (C := C) ((norm_nonneg _).trans (le_max_left ..)) ?_ ?_
  · intro n
    filter_upwards [Lp.coeFn_smul (a n)
      (realize s h (Stress.Insertion.Radial.flow G Δ (ratio n).val y)),
      scale_bound s h hB n] with ω hm hc
    unfold Y
    rw [hm,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (ha₀ n),mul_comm C]
    exact mul_le_mul (ha n) (hc.trans (le_max_right _ _)) (abs_nonneg _) (by positivity)
  intro n
  unfold Y
  have hq : a n • Stress.Insertion.Radial.flow G Δ (ratio n).val z = z := by
    rw [hz _ (ratio_unit n),smul_smul,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos (ratio n).property d).ne',one_smul]
  have hw := Stress.Multiple.Expansion.orthogonal_decay s.geometry.conformal s.geometry.bounded
    (Nat.cast_nonneg _) (ratio_unit n) ho
  rw [Real.rpow_natCast] at hw
  rw [← map_smul,← map_sub,LinearIsometry.norm_map,norm_sub_rev]
  have hs : a n • Stress.Insertion.Radial.flow G Δ (ratio n).val y - z =
      a n • Stress.Insertion.Radial.flow G Δ (ratio n).val (y-z) := by
    rw [map_sub,smul_sub,hq]
  rw [hs,norm_smul_of_nonneg (ha₀ n).le]
  refine (mul_le_mul (ha n) hw (norm_nonneg _) (by positivity)).trans ?_
  have hv : ((2:ℝ)^3)^n * ((ratio n).val^(3+3*p)*‖y-z‖) =
      ‖y-z‖ * ((1/2:ℝ)^(3*p))^n := by
    rw [← mul_assoc,pow_add,← mul_assoc,ratio_cancel,one_mul,mul_comm]
    change ‖y-z‖ * (((1/2:ℝ)^n)^(3*p)) = _
    rw [← pow_mul,← pow_mul,mul_comm n]
  rw [hv]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)

theorem emission_moment (hd : d ≤ 3) (hz : Eigen G Δ d z) (hp : 2 ≤ p)
    (x : Point 2) (r : Spacing) :
    MemLp (emission s h d z x r) p (normalizedLaw Q).toMeasure := by
  have ht : MemLp (chart s h x r z) p (normalizedLaw Q).toMeasure :=
    (memLp_congr_ae (Lp.coeFn_compMeasurePreserving _ (preserving s x r))).mpr
      ((realize_low s h hd hz hp).comp_measurePreserving (preserving s x r))
  exact (memLp_congr_ae (Lp.coeFn_smul _ _)).mpr (ht.const_smul _)

theorem emission_cost (z : space Q Δ) (p : ℕ) (x : Point 2) (r : Spacing) :
    lpNorm (emission s h d z x r) p (normalizedLaw Q).toMeasure =
      (r.val^d)⁻¹ * lpNorm (realize s h z) p (normalizedLaw Q).toMeasure := by
  have hc : 0 ≤ (r.val^d)⁻¹ * r.val^3 :=
    mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg r.property.le _)) (pow_nonneg r.property.le _)
  rw [emission_eq,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_smul _ _),toReal_eLpNorm,
    lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg hc,insertion_cost,mul_assoc,
    mul_inv_cancel_left₀ (pow_ne_zero 3 r.property.ne')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
