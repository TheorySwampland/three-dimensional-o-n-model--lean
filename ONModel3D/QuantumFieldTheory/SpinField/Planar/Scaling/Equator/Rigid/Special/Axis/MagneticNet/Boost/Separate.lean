module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Frame
import UniqueCFT.Conformal.Spectrum.Rotation
import UniqueCFT.Geometry.Pulse.PlaneShift
import Mathlib.Tactic.Linarith

/-! A supporting wedge at each exterior point of a spatial disk. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Set
open QFTInfra.Foundation.Minkowski
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.GNS.Spectrum.SpatialRotation

private theorem frame_rotation (a : Circle) (d : ℂ) (x : Point) :
    Transfer.frame (plane d) (matrix a) (proper a) x = turn a x + plane d := by
  have h : UniqueCFT.Diamond.nullFrame = Margin.wedgeCoordinates := by
    apply DFunLike.coe_injective
    funext v
    rw [Margin.wedgeCoordinates_apply]
    rfl
  rw [Transfer.frame_apply, Transfer.lorentzFrame_apply, ← h]
  rfl

private theorem time_position_ext {p q : Point} (ht : time p = time q)
    (hz : position p = position q) : p = q := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  change p.2.1 = q.2.1 at hre
  change (p.1+p.2.2)/2 = (q.1+q.2.2)/2 at him
  unfold time at ht
  exact Prod.ext (by linarith) (Prod.ext hre (by linarith))

private theorem turn_develop (a : Circle) {U V : Set ℂ} (h : ∀ z ∈ U, rotation a z ∈ V)
    {x : Point} (hx : x ∈ develop U) : turn a x ∈ develop V := by
  rw [mem_develop, time_turn, position_turn]
  intro b hb
  have hb' : (rotation a).symm b ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hb
  have hs := h _ (mem_develop.mp hx _ hb')
  rwa [map_add, map_smul, LinearIsometryEquiv.apply_symm_apply] at hs

private theorem turn_plane (a : Circle) (z : ℂ) : turn a (plane z) = plane (rotation a z) := by
  rw [coordinates, time_plane, position_plane, plane_eq]

/-- A point outside the closed disk lies inside a Poincaré wedge that
is spacelike to the development of the open disk. -/
theorem separating_wedge {z y : ℂ} {r : ℝ} (hr : 0 < r) (hy : y ∈ (Metric.closedBall z r)ᶜ) :
    ∃ (p : Point) (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L),
      plane y ∈ wedge p L hL ∧
        ∀ x ∈ develop (Metric.ball z r), ∀ w ∈ wedge p L hL, spacelike x w := by
  have hdist : r < dist y z := lt_of_not_ge fun h => hy (Metric.mem_closedBall.mpr h)
  have hne : y ≠ z := by
    rintro rfl
    rw [dist_self] at hdist
    linarith
  obtain ⟨a,ha⟩ := align y z hne
  let c := (rotation a z).im + (r + dist y z)/2
  let b : ℂ := ⟨0,c⟩
  let d := (rotation a).symm b
  let F := Transfer.frame (plane d) (matrix a⁻¹) (proper a⁻¹)
  have hd : rotation a d = b := (rotation a).apply_symm_apply _
  have hF (q : Point) : turn a (F q) = q + plane b := by
    apply time_position_ext
    · rw [time_turn, time_add_plane]
      change time (Transfer.frame (plane d) (matrix a⁻¹) (proper a⁻¹) q) = time q
      rw [frame_rotation, time_add_plane, time_turn]
    · rw [position_turn, position_add_plane]
      change rotation a (position (Transfer.frame (plane d) (matrix a⁻¹) (proper a⁻¹) q)) = _
      rw [frame_rotation, position_add_plane, position_turn, map_add, hd, ← rotation_symm,
        LinearIsometryEquiv.apply_symm_apply]
  have hyc : c < (rotation a y).im := by dsimp only [c]; linarith
  refine ⟨plane d,matrix a⁻¹,proper a⁻¹,?_,?_⟩
  · obtain ⟨q,hq⟩ := F.surjective (plane y)
    refine ⟨q,?_,hq⟩
    have hq' := hF q
    rw [hq, turn_plane] at hq'
    have h₁ := congrArg Prod.fst hq'
    have h₂ := congrArg (fun w : Point => w.2.2) hq'
    change (rotation a y).im = q.1 + c at h₁
    change (rotation a y).im = q.2.2 + c at h₂
    change q ∈ region (const 0)
    rw [region_const]
    exact ⟨by linarith,by linarith⟩
  · intro x hx w hw
    obtain ⟨q,hq,rfl⟩ := hw
    have hx' : turn a x ∈ develop (below c) := by
      apply turn_develop a _ hx
      intro v hv
      have hv' := Metric.mem_ball.mp hv
      have hi := Complex.im_le_norm (rotation a v - rotation a z)
      rw [Complex.sub_im, ← dist_eq_norm, LinearIsometryEquiv.dist_map] at hi
      change (rotation a v).im < c
      dsimp only [c]
      linarith
    have hw' : turn a (F q) ∈ develop (above c) := by
      change q ∈ region (const 0) at hq
      rw [region_const] at hq
      rw [hF, develop_above_plane]
      change c < q.1 + c ∧ c < q.2.2 + c
      exact ⟨by linarith [hq.1],by linarith [hq.2]⟩
    have hd' : Disjoint (below c) (above c) := disjoint_left.mpr fun v hv hv' =>
      (show v.im < c from hv).not_gt hv'
    exact (spacelike_turn a _ _).mpr (spacelike_develop hd' hx' hw')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
