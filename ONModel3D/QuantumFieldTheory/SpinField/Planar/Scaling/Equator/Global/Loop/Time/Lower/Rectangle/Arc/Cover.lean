module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Arc.Circle
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Arc.Circle
public import UniqueCFT.Entropy.Contact.Covariance
public import UniqueCFT.Entropy.Notch.Level
public import UniqueCFT.Entropy.Pulse.Net
public import UniqueCFT.Geometry.Pulse.DevelopAlgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rigid transport identifies each small local section of an
arbitrary circle with the seam in the centered disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open Set Metric Real
open UniqueCFT.Geometry.Wedge UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep
open UniqueCFT.Geometry.Pulse (develop plane_develop isOpen_develop)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H} {Ω : H}

theorem circle_cover (hc : UniqueCFT.Entropy.Notch.Compatible (planeNet N) N)
    (hr : PlanarRigid Ω (planeNet N)) {L : ℝ} (hL : 0 < L)
    (h : ∀ r : ℝ, 0 < r → r < L/8 →
      planeNet N (ball 0 r) = planeNet N (ball 0 r \ sphere (↑(√(L^2-r^2)) : ℂ) L)) :
    CircleCover (planeNet N) L := by
  intro A hA _ c T hOff
  have hOpen := N.isOpen_localRegion T
  have hAway {z : ℂ} (hz : z ∈ A \ sphere c L) : UniqueCFT.Geometry.Pulse.plane z ∈ N.localRegion T := by
    obtain ⟨d,hd,_,hle⟩ := hOff z hz
    refine ⟨develop (ball z d),isOpen_develop isOpen_ball,?_,?_⟩
    · change z ∈ UniqueCFT.Geometry.Pulse.plane ⁻¹' develop (ball z d)
      rw [plane_develop]
      exact mem_ball_self hd
    · rwa [← planeNet_open N isOpen_ball]
  refine (hc hA hOpen ?_).trans (N.localRegion_le T)
  rintro _ ⟨y,hy,rfl⟩
  by_cases hyC : y ∈ sphere c L
  · obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hA y hy
    let r := min (L/16) (d/4)
    have hR : 0 < r := lt_min (by positivity) (by positivity)
    have hRd : r ≤ d/4 := min_le_right ..
    have hRL : r ≤ L/16 := min_le_left ..
    have hSmall : r < L/8 := by linarith only [hRL,hL]
    let a := Graph.arc L r
    have hyNorm : ‖y-c‖ = L := by simpa only [mem_sphere,dist_eq_norm] using hyC
    have hyNe : y-c ≠ 0 := by
      intro hy₀
      rw [hy₀,norm_zero] at hyNorm
      exact hL.ne' hyNorm.symm
    let k : ℂ := -(L:ℂ)/(y-c)
    have hk : k ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (by
      change ‖-(L:ℂ)/(y-c)‖ = 1
      rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL,hyNorm,div_self hL.ne'])
    let ρ : Circle := ⟨k,hk⟩
    let b := rotation ρ c - (a:ℂ)
    let g (z : ℂ) := rotation ρ z - b
    have hg (z : ℂ) : g z = rotation ρ (z-c) + (a:ℂ) := by
      change rotation ρ z - (rotation ρ c - (a:ℂ)) = _
      rw [map_sub]
      abel
    have hgc : g c = (a:ℂ) := by rw [hg,sub_self,map_zero,zero_add]
    have hgy : g y = (a:ℂ)-(L:ℂ) := by
      rw [hg,rotation_apply]
      change k*(y-c)+(a:ℂ) = _
      rw [show k = -(L:ℂ)/(y-c) from rfl,div_mul_cancel₀ _ hyNe,sub_eq_add_neg,add_comm]
    have hdist (z w : ℂ) : dist (g z) (g w) = dist z w := by
      change dist (rotation ρ z-b) (rotation ρ w-b) = _
      rw [dist_sub_right,(rotation ρ).isometry.dist_eq]
    have hgyNorm : ‖g y‖ ≤ r/4 := by
      rw [hgy,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      have he := small_arc_lip hL hSmall (x := r) (y := 0)
        (by rw [abs_of_pos hR]) (by simpa only [abs_zero] using hR.le)
      have hZero : Graph.arc L 0 = L := by simp [Graph.arc,Real.sqrt_sq hL.le]
      rw [hZero,sub_zero,abs_of_pos hR] at he
      exact he
    let S := ball (0 : ℂ) r \ sphere (a:ℂ) L
    let B := g ⁻¹' ball 0 r
    let C := g ⁻¹' S
    have hS : IsOpen S := isOpen_ball.sdiff isClosed_sphere
    have hcont : Continuous g := (rotation ρ).continuous.sub continuous_const
    have hB : IsOpen B := isOpen_ball.preimage hcont
    have hC : IsOpen C := hS.preimage hcont
    have hyB : y ∈ B := by
      change g y ∈ ball 0 r
      rw [mem_ball,dist_zero_right]
      linarith only [hgyNorm,hR]
    have hBA : B ⊆ A := by
      intro z hz
      apply hball
      have hz' : ‖g z‖ < r := by
        change g z ∈ ball 0 r at hz
        simpa only [mem_ball,dist_zero_right] using hz
      have htri := dist_triangle (g z) 0 (g y)
      rw [hdist,dist_zero_right,dist_zero_left] at htri
      exact mem_ball.mpr (by linarith only [htri,hz',hgyNorm,hRd,hd])
    have hSphere : g ⁻¹' sphere (a:ℂ) L = sphere c L := by
      ext z
      simp only [mem_preimage,mem_sphere,← hgc,hdist]
    obtain ⟨u,_,hu⟩ := hr ρ b
    have hBC : planeNet N B = planeNet N C :=
      (hu _ isOpen_ball isBounded_ball).trans ((congrArg (conjugate u) (h r hR hSmall)).trans
        (hu S hS (isBounded_ball.subset sdiff_subset)).symm)
    have hCimage : UniqueCFT.Geometry.Pulse.plane '' C ⊆ N.localRegion T := by
      rintro _ ⟨z,hz,rfl⟩
      have hz' : g z ∈ S := hz
      have hNon : z ∉ sphere c L := fun hzC =>
        hz'.2 (show z ∈ g ⁻¹' sphere (a:ℂ) L by rwa [hSphere])
      exact hAway ⟨hBA hz'.1,hNon⟩
    refine ⟨develop B,isOpen_develop hB,?_,?_⟩
    · change y ∈ UniqueCFT.Geometry.Pulse.plane ⁻¹' develop B
      rwa [plane_develop]
    · rw [← planeNet_open N hB,hBC]
      exact (hc hC hOpen hCimage).trans (N.localRegion_le T)
  · exact hAway ⟨hy,hyC⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end
