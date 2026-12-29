module

public import UniqueCFT.Entropy.Pulse.FlatSeam
public import UniqueCFT.Entropy.Pulse.Net
public import UniqueCFT.Entropy.Contact.Covariance
import UniqueCFT.Entropy.SweepRoot
import Mathlib.Tactic.Linarith

/-! Removal of an affine line on the physical plane. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale

open Set Metric UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {T : VonNeumannAlgebra H} {A : Set ℂ}

private theorem rotated_line (hr : PlanarRigid Ω (planeNet N)) (hh : HorizontalRemoval N)
    (a : Circle) (t : ℝ) (ho : IsOpen A) (hb : Bornology.IsBounded A)
    (h : ∀ z ∈ A, (rotation a z).im ≠ t → plane z ∈ N.localRegion T) :
    N.alg (develop A) ≤ T := by
  obtain ⟨u,_,hu⟩ := hr.rotate a
  have hEq (B : Set ℂ) (hB : IsOpen B) (hw : Bornology.IsBounded B) :
      N.alg (develop B) = conjugate u (N.alg (develop (rotation a '' B))) := by
    have ho' : IsOpen (rotation a '' B) := (rotation a).toHomeomorph.isOpenMap _ hB
    have hb' := (rotation a).isometry.lipschitzWith.isBounded_image hw
    have h' := hu (rotation a '' B) ho' hb'
    rw [preimage_image_eq _ (rotation a).injective,planeNet_open N hB,planeNet_open N ho'] at h'
    exact h'
  rw [hEq A ho hb,conjugate_le]
  apply hh t _ _ ((rotation a).toHomeomorph.isOpenMap _ ho)
  rintro _ ⟨z,hz,rfl⟩ hne
  obtain ⟨r,hr',hsub⟩ := exists_small_develop (N.isOpen_localRegion T) (h z hz hne)
  have hle := (N.mono hsub).trans (N.localRegion_le T)
  rw [hEq _ isOpen_ball isBounded_ball,conjugate_le] at hle
  refine (N.localRegion_iff _ (isOpen_develop ((rotation a).toHomeomorph.isOpenMap _ isOpen_ball))).mpr
    hle ?_
  change rotation a z ∈ plane ⁻¹' develop (rotation a '' ball z r)
  rw [plane_develop]
  exact mem_image_of_mem _ (mem_ball_self hr')

private theorem affine_bounded (hr : PlanarRigid Ω (planeNet N)) (hh : HorizontalRemoval N)
    {x y c : ℝ} (hn : ¬∀ z : ℂ, x*z.re + y*z.im + c = 0)
    (ho : IsOpen A) (hb : Bornology.IsBounded A)
    (h : ∀ z ∈ A, x*z.re + y*z.im + c ≠ 0 → plane z ∈ N.localRegion T) :
    N.alg (develop A) ≤ T := by
  let v : ℂ := ⟨y,x⟩
  by_cases hv : v = 0
  · have hx : x = 0 := congrArg Complex.im hv
    have hy : y = 0 := congrArg Complex.re hv
    have hc : c ≠ 0 := fun hc => hn (by simp [hx,hy,hc])
    exact hh 0 A T ho (fun z hz _ => h z hz (by simpa only [hx,hy,zero_mul,zero_add] using hc))
  let a := direction v
  let t := -c / ‖v‖
  have hnorm := norm_pos_iff.mpr hv
  have he (z : ℂ) : ‖v‖ * (rotation a z).im = x*z.re + y*z.im := by
    have h' := congrArg Complex.im (congrArg (fun w : ℂ => w*z) (norm_mul_direction v))
    rw [mul_assoc, ← rotation_apply] at h'
    simpa only [a,v,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,zero_add,
      add_comm] using h'
  apply rotated_line hr hh a t ho hb
  intro z hz hne
  apply h z hz
  intro hzero
  apply hne
  apply (eq_div_iff hnorm.ne').mpr
  change (rotation a z).im * ‖v‖ = -c
  rw [mul_comm,he]
  linarith only [hzero]

/-- Local generation away from one nontrivial affine line suffices for
all points in the development, including the seam. -/
theorem affine_line (hr : PlanarRigid Ω (planeNet N)) (hh : HorizontalRemoval N)
    {x y c : ℝ} (hn : ¬∀ z : ℂ, x*z.re + y*z.im + c = 0)
    (ho : IsOpen A) (h : ∀ z ∈ A, x*z.re + y*z.im + c ≠ 0 → plane z ∈ N.localRegion T) :
    N.alg (develop A) ≤ T := by
  apply N.generate _ _ (isOpen_develop ho)
  intro p hp
  obtain ⟨K,hK⟩ := (show Bornology.IsBounded (shadow p) from isBounded_closedBall).exists_norm_le
  let B := A ∩ ball (0:ℂ) (K+1)
  have hB : IsOpen B := ho.inter isOpen_ball
  have hb : Bornology.IsBounded B := isBounded_ball.subset inter_subset_right
  refine ⟨develop B,isOpen_develop hB,?_,affine_bounded hr hh hn hB hb ?_⟩
  · intro z hz
    exact ⟨hp hz,mem_ball.mpr (by rw [dist_zero_right]; exact (hK z hz).trans_lt (lt_add_one _))⟩
  exact fun z hz hne => h z hz.1 hne

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale
end
