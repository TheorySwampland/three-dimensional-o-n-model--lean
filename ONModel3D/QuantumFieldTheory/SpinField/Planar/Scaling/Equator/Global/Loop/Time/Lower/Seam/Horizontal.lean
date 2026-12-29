module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Roof
public import UniqueCFT.Entropy.Notch.Level

/-! Rigid transport and time-zero compatibility extend disk opening to a horizontal line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Seam

open Filter Set Metric
open UniqueCFT.Geometry.Wedge UniqueCFT.Entropy
open UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R r : ℝ}
    {A B X Y D P : Set ℂ}

open UniqueCFT.Geometry.Pulse (plane develop plane_develop isOpen_develop)

theorem centered (hr : PlanarRigid Ω (planeNet N))
    (h : ∀ r : ℝ, 0 < r → planeNet N (ball 0 r) =
      planeNet N (ball 0 r ∩ {z : ℂ | z.re ≠ 0})) (x : ℂ) (hr' : 0 < r) :
    planeNet N (ball x r) = planeNet N (ball x r ∩ {z : ℂ | z.im ≠ x.im}) := by
  let a : Circle := ⟨Complex.I,mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  let f := fun z => rotation a z - rotation a x
  obtain ⟨u,_,hu⟩ := hr a (rotation a x)
  have hb : f ⁻¹' ball 0 r = ball x r := by
    ext z
    rw [mem_preimage,mem_ball,dist_zero_right,mem_ball]
    change ‖rotation a z - rotation a x‖ < r ↔ _
    rw [← dist_eq_norm,(rotation a).isometry.dist_eq]
  have hc : f ⁻¹' {z : ℂ | z.re ≠ 0} = {z : ℂ | z.im ≠ x.im} := by
    ext z
    change (rotation a z - rotation a x).re ≠ 0 ↔ _
    rw [Complex.sub_re,sub_ne_zero,rotation_apply,rotation_apply,
      show (a:ℂ) = Complex.I from rfl,Complex.I_mul_re,Complex.I_mul_re,Ne,neg_inj]
    rfl
  rw [← hb,← hc,← preimage_inter]
  have ho : IsOpen (ball (0:ℂ) r ∩ {z | z.re ≠ 0}) :=
    isOpen_ball.inter (isOpen_ne_fun Complex.continuous_re continuous_const)
  exact (hu _ isOpen_ball isBounded_ball).trans ((congrArg (conjugate u) (h r hr')).trans
    (hu _ ho (isBounded_ball.subset inter_subset_left)).symm)

theorem horizontal (hc : Notch.Compatible (planeNet N) N) (hr : PlanarRigid Ω (planeNet N))
    (h : ∀ r : ℝ, 0 < r → planeNet N (ball 0 r) =
      planeNet N (ball 0 r ∩ {z : ℂ | z.re ≠ 0})) :
    HorizontalRemoval N := by
  intro t A T ha ht
  rw [← planeNet_open N ha]
  apply le_trans (b := N.alg (N.localRegion T)) _ (N.localRegion_le T)
  apply hc ha (N.isOpen_localRegion _)
  rintro _ ⟨x,hx,rfl⟩
  by_cases hxt : x.im = t
  · obtain ⟨r,hp,hi⟩ := Metric.isOpen_iff.mp ha x hx
    have ho : IsOpen (ball x r ∩ {z | z.im ≠ x.im}) :=
      isOpen_ball.inter (isOpen_ne_fun Complex.continuous_im continuous_const)
    refine ⟨_,isOpen_develop (isOpen_ball (x := x) (ε := r)),?_,?_⟩
    · change x ∈ plane ⁻¹' develop (ball x r)
      rw [plane_develop]
      exact mem_ball_self hp
    rw [← planeNet_open N isOpen_ball,centered hr h x hp]
    refine le_trans (b := N.alg (N.localRegion T)) (hc ho (N.isOpen_localRegion _) ?_)
      (N.localRegion_le T)
    rintro _ ⟨z,hz,rfl⟩
    exact ht _ (hi hz.1) (fun he => hz.2 (he.trans hxt.symm))
  exact ht x hx hxt

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
