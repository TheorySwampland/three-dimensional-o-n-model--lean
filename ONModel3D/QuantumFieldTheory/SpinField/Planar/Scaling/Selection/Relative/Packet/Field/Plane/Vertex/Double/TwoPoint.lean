module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Cross
import Mathlib.Tactic.Linarith

/-! The two insertions at separated radii have the exact cubic
two-point coefficient. The coefficient follows from the large
distance limit of the same normalized sphere realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical Stress Filter
open QFTInfra.Foundation (Point radius)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Recovery.Strong.Magnetic (info_mono)
open Stress.Insertion.Radial (Eigen Lowest)
open Annulus.Symmetry (fixedEigen mem_eigen)
open Annulus.Symmetry.Physical.Translation (shift)
open Stress.Geometry (radius_smul radius_neg)
open Current.Lattice.Unique (disk_clear)
open scoped RealInnerProductSpace Topology

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Critical.Interaction.OrthogonalLaw (normalizedLaw Q))
    {z : space Q Δ} {x y e : Point 2} {r R : Spacing} {d : ℝ}

local notation "G" => magneticExtension (normalizedKernel Q)

theorem insertion_separated (z : space Q Δ) (hd : r.val + R.val ≤ radius (x-y)) :
    insertion s h z y R ∈ Radial.exterior s x r := by
  have hc : chamber y R ⊆ remote x r := @disk_clear x y R r (by
    simpa only [add_comm] using hd)
  apply (remote_mem s x r _).mpr
  exact ((chamber_mem s y R _).mp (insertion_inside s h z y R)).mono (info_mono hc)

theorem pair_offset (z : space Q Δ) (x y : Point 2) (r R : Spacing) :
    ⟪insertion s h z x r,insertion s h z y R⟫ =
      ⟪insertion s h z (x-y) r,insertion s h z 0 R⟫ := by
  conv_rhs => rw [← (shift s y).inner_map_map]
  rw [shift_insertion,shift_insertion,sub_add_cancel,zero_add]

private abbrev quarter : Spacing := ⟨1/4,by norm_num⟩

private def reference (z : space Q Δ) (e : Point 2) : ℝ :=
    ⟪insertion s h z e quarter,insertion s h z 0 quarter⟫

private theorem radius_ray (he : radius e = 1) (hd : 0 < d) :
    radius (d • e) = d := by rw [radius_smul hd.le,he,mul_one]

private theorem scaled_pair (z : space Q Δ) (e : Point 2) (D : Spacing) :
    D.val^6 * ⟪insertion s h z (D.val • e) (Dilation.mesh D quarter),
      insertion s h z 0 (Dilation.mesh D quarter)⟫ = reference s h z e := by
  have hh := (place s 0 D).inner_map_map (insertion s h z e quarter)
    (insertion s h z 0 quarter)
  rw [scale_insertion,scale_insertion,smul_zero,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,← pow_add] at hh
  exact hh

private theorem ray_pair_reference (hz : Eigen G Δ 3 z)
    (he : radius e = 1) (hd : 0 < d) (hr : r.val + R.val ≤ d) :
    d^6 * ⟪insertion s h z (d • e) r,insertion s h z 0 R⟫ = reference s h z e := by
  let D : Spacing := ⟨d,hd⟩
  let T := Dilation.mesh D quarter
  let A := min r T
  let B := min R T
  have hT : T.val = d/4 := by change d*(1/4) = d/4; ring
  have hx : radius (d • e - 0) = d := by rw [sub_zero,radius_ray he hd]
  have hy : radius (0 - d • e) = d := by rw [zero_sub,radius_neg,radius_ray he hd]
  have ha₁ : A.val ≤ r.val := min_le_left ..
  have ha₂ : A.val ≤ T.val := min_le_right ..
  have hb₁ : B.val ≤ R.val := min_le_left ..
  have hb₂ : B.val ≤ T.val := min_le_right ..
  have h₁ : r.val + B.val ≤ radius (d • e - 0) := by
    rw [hx]
    linarith only [hr,hb₁]
  have h₄ : T.val + A.val ≤ radius (0 - d • e) := by
    rw [hy]
    linarith only [ha₂,hT,hd]
  have h₅ : R.val + r.val ≤ radius (0 - d • e) := by
    rw [hy,add_comm]
    exact hr
  have h₆ : T.val + T.val ≤ radius (d • e - 0) := by
    rw [hx,hT]
    linarith only [hd]
  have hw : ⟪insertion s h z (d • e) r,insertion s h z 0 R⟫ =
      ⟪insertion s h z (d • e) T,insertion s h z 0 T⟫ := by
    calc
      _ = ⟪insertion s h z 0 B,insertion s h z (d • e) r⟫ := by
        rw [real_inner_comm]
        exact (insertion_pair s h hz hb₁ (insertion_separated s h z h₅)).symm
      _ = ⟪insertion s h z (d • e) A,insertion s h z 0 B⟫ := by
        rw [real_inner_comm]
        exact (insertion_pair s h hz ha₁ (insertion_separated s h z h₁)).symm
      _ = ⟪insertion s h z 0 T,insertion s h z (d • e) A⟫ := by
        rw [real_inner_comm]
        exact insertion_pair s h hz hb₂ (insertion_separated s h z h₄)
      _ = ⟪insertion s h z (d • e) T,insertion s h z 0 T⟫ := by
        rw [real_inner_comm]
        exact insertion_pair s h hz ha₂ (insertion_separated s h z h₆)
  rw [hw]
  exact scaled_pair s h z e D

private theorem reference_value (hz : z ∈ fixedEigen s ho 3) (hl : Lowest z)
    (he : radius e = 1) : reference s h z e = ‖z‖^2 := by
  let d (n : ℕ) : ℝ := (n:ℝ)+3
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hr (n : ℕ) : unit.val + unit.val ≤ d n := by
    change (1:ℝ)+1 ≤ (n:ℝ)+3
    linarith only [show 0 ≤ (n:ℝ) by positivity]
  have hdin : Tendsto d atTop atTop :=
    tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n => d n • e) atTop (comap radius atTop) :=
    tendsto_comap_iff.mpr (hdin.congr fun n => (radius_ray he (hd n)).symm)
  have hlim := (distant_read s h ho hz hl (insertion_inside s h z 0 unit)).comp ht
  have hs : response s h z unit (insertion s h z 0 unit) = ‖z‖^2 := by
    rw [response_apply,insertion,real_inner_smul_right,LinearIsometry.inner_map_map,
      real_inner_self_eq_norm_sq]
    norm_num [unit]
  rw [hs] at hlim
  have hf : Tendsto (fun _ : ℕ => reference s h z e) atTop (𝓝 (‖z‖^2)) := by
    refine hlim.congr fun n => ?_
    change radius (d n • e)^6 *
      ⟪insertion s h z (d n • e) unit,insertion s h z 0 unit⟫ = _
    rw [radius_ray he (hd n)]
    exact ray_pair_reference s h (mem_eigen.mp hz.1) he (hd n) (hr n)
  exact tendsto_nhds_unique tendsto_const_nhds hf

theorem ray_pair (hz : z ∈ fixedEigen s ho 3) (hl : Lowest z)
    (he : radius e = 1) (hd : 0 < d) (hr : r.val + R.val ≤ d) :
    ⟪insertion s h z (d • e) r,insertion s h z 0 R⟫ = (d^6)⁻¹ * ‖z‖^2 := by
  have hh := (ray_pair_reference s h (mem_eigen.mp hz.1) he hd hr).trans
    (reference_value s h ho hz hl he)
  rw [inv_mul_eq_div]
  exact (eq_div_iff (pow_ne_zero 6 hd.ne')).mpr (by simpa only [mul_comm] using hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
