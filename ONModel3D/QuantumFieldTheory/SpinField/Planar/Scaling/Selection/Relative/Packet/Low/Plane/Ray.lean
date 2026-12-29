module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Emission
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Far
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Two disjoint insertions of one primary have the exact power law
of its energy. The constant is read from their limit at infinite
distance with the same sphere realization. -/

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
open Stress.Geometry (radius_smul radius_neg)

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Critical.Interaction.OrthogonalLaw (normalizedLaw Q))
    {z : space Q Δ} {e : Point 2} {r R : Spacing} {l : ℝ}
local notation "G" => magneticExtension (normalizedKernel Q)

private abbrev quarter : Spacing := ⟨1/4,by norm_num⟩

private def reference (d : ℝ) (z : space Q Δ) (e : Point 2) : ℝ :=
  ⟪emission s h d z e quarter,emission s h d z 0 quarter⟫

private theorem radius_ray (he : radius e = 1) (hl : 0 < l) : radius (l • e) = l := by
  rw [radius_smul hl.le,he,mul_one]

private theorem scaled_pair (z : space Q Δ) (e : Point 2) (D : Spacing) :
    D.val^(2*d) * ⟪emission s h d z (D.val • e) (Dilation.mesh D quarter),
      emission s h d z 0 (Dilation.mesh D quarter)⟫ = reference s h d z e := by
  have hh := (place s 0 D).inner_map_map (emission s h d z e quarter)
    (emission s h d z 0 quarter)
  rw [scale_emission,scale_emission,smul_zero,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,← Real.rpow_add D.property,← two_mul] at hh
  exact hh

private theorem ray_reference (hz : Eigen G Δ d z)
    (he : radius e = 1) (hl : 0 < l) (hr : r.val + R.val ≤ l) :
    l^(2*d) * ⟪emission s h d z (l • e) r,emission s h d z 0 R⟫ = reference s h d z e := by
  let D : Spacing := ⟨l,hl⟩
  let T := Dilation.mesh D quarter
  let A := min r T
  let B := min R T
  have hT : T.val = l/4 := by change l*(1/4) = l/4; ring
  have hx : radius (l • e - 0) = l := by rw [sub_zero,radius_ray he hl]
  have hy : radius (0 - l • e) = l := by rw [zero_sub,radius_neg,radius_ray he hl]
  have ha₁ : A.val ≤ r.val := min_le_left ..
  have ha₂ : A.val ≤ T.val := min_le_right ..
  have hb₁ : B.val ≤ R.val := min_le_left ..
  have hb₂ : B.val ≤ T.val := min_le_right ..
  have h₁ : r.val + B.val ≤ radius (l • e - 0) := by
    rw [hx]
    linarith only [hr,hb₁]
  have h₄ : T.val + A.val ≤ radius (0 - l • e) := by
    rw [hy]
    linarith only [ha₂,hT,hl]
  have h₅ : R.val + r.val ≤ radius (0 - l • e) := by
    rw [hy,add_comm]
    exact hr
  have h₆ : T.val + T.val ≤ radius (l • e - 0) := by
    rw [hx,hT]
    linarith only [hl]
  have hw : ⟪emission s h d z (l • e) r,emission s h d z 0 R⟫ =
      ⟪emission s h d z (l • e) T,emission s h d z 0 T⟫ := by
    calc
      _ = ⟪emission s h d z 0 B,emission s h d z (l • e) r⟫ := by
        rw [real_inner_comm]
        exact (emission_pair s h hz hb₁ (emission_separated s h z h₅)).symm
      _ = ⟪emission s h d z (l • e) A,emission s h d z 0 B⟫ := by
        rw [real_inner_comm]
        exact (emission_pair s h hz ha₁ (emission_separated s h z h₁)).symm
      _ = ⟪emission s h d z 0 T,emission s h d z (l • e) A⟫ := by
        rw [real_inner_comm]
        exact emission_pair s h hz hb₂ (emission_separated s h z h₄)
      _ = ⟪emission s h d z (l • e) T,emission s h d z 0 T⟫ := by
        rw [real_inner_comm]
        exact emission_pair s h hz ha₂ (emission_separated s h z h₆)
  rw [hw]
  exact scaled_pair s h z e D

private theorem reference_value (hd : d ≤ 3) (hz : z ∈ fixedEigen s ho d) (hl : Lowest z)
    (he : radius e = 1) : reference s h d z e = ‖z‖^2 := by
  let l (n : ℕ) : ℝ := (n:ℝ)+3
  have hl₀ (n : ℕ) : 0 < l n := by dsimp [l]; positivity
  have hr (n : ℕ) : unit.val + unit.val ≤ l n := by
    change (1:ℝ)+1 ≤ (n:ℝ)+3
    linarith only [show 0 ≤ (n:ℝ) by positivity]
  have hlin : Tendsto l atTop atTop :=
    tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n => l n • e) atTop (comap radius atTop) :=
    tendsto_comap_iff.mpr (hlin.congr fun n => (radius_ray he (hl₀ n)).symm)
  have hlim := (distant_low s h ho hd hz hl
    (emission_inside s h (d := d) z 0 unit)).comp ht
  have hs : answer s h d z unit (emission s h d z 0 unit) = ‖z‖^2 := by
    rw [answer_apply,emission,real_inner_smul_right,LinearIsometry.inner_map_map,
      real_inner_self_eq_norm_sq,show unit.val = 1 from rfl,Real.one_rpow,inv_one,one_mul,one_mul]
  rw [hs] at hlim
  have hf : Tendsto (fun _ : ℕ => reference s h d z e) atTop (𝓝 (‖z‖^2)) := by
    refine hlim.congr fun n => ?_
    change radius (l n • e)^(2*d) *
      ⟪insertion s h z (l n • e) unit,emission s h d z 0 unit⟫ = _
    rw [radius_ray he (hl₀ n),← emission_unit s h (d := d)]
    exact ray_reference s h (mem_eigen.mp hz.1) he (hl₀ n) (hr n)
  exact tendsto_nhds_unique tendsto_const_nhds hf

theorem ray_low (hd : d ≤ 3) (hz : z ∈ fixedEigen s ho d) (hl : Lowest z)
    (he : radius e = 1) (hl₀ : 0 < l) (hr : r.val + R.val ≤ l) :
    ⟪emission s h d z (l • e) r,emission s h d z 0 R⟫ = (l^(2*d))⁻¹ * ‖z‖^2 := by
  have hh := (ray_reference s h (mem_eigen.mp hz.1) he hl₀ hr).trans
    (reference_value s h ho hd hz hl he)
  rw [inv_mul_eq_div]
  exact (eq_div_iff (Real.rpow_pos_of_pos hl₀ _).ne').mpr (by simpa only [mul_comm] using hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
