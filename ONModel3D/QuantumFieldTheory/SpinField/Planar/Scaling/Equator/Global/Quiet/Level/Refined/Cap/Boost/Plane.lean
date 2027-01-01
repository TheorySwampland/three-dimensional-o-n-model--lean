module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Carry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Sphere
public import UniqueCFT.Geometry.Pulse.DevelopBasis
public import UniqueCFT.Entropy.Pulse.Net
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Actual

/-! The spatial disk inversion acts on sufficiently small developed
neighborhoods of every nonzero point of the horizontal plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost

open Rigid.Special.Axis.Dilation (Space Speed core unit)
open Thermal.Dose.Transport.Physical (inversion scaling clock turn disk)
open UniqueCFT.Geometry.Wedge (Motion Point Translation conjugate conjugate_mul conjugate_inv
  conjugate_mono)
open UniqueCFT.Modular.Inclusion (Ground Kinematics boostAt)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Real (exp log)
open scoped Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {U W : Motion H} {J : Conjugation H} {p q x y : Point}
    {u w σ t r : ℝ} {z : ℂ}

open Metric Set
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open planeNet_monotone)
open UniqueCFT.Geometry.Pulse (plane develop exists_small_develop isOpen_develop plane_develop)
open UniqueCFT.Modular.Inclusion (mirror StandardAt)
open Thermal.Dose.Transport.Physical (develop_disc)
open Corner (circle Circles)

variable (h : Speed G T)

private theorem planar (hc : Circles G) {A : Set ℂ} (ho : IsOpen A) (ha : 0 ∉ A) :
    (inversion h).image (planeNet G.net A) = planeNet G.net (Corner.flip '' A) := by
  have hd : planeNet G.net (ball 0 1) = disk G 1 := by
    rw [planeNet_open _ isOpen_ball,disk,← develop_disc]
    rfl
  have he : ∃ k : StandardAt (planeNet G.net (ball 0 1)) G.vacuum,
      (mirror k).image (planeNet G.net A) = planeNet G.net (Corner.flip '' A) := by
    obtain ⟨k,hk⟩ := hc 0 1 one_pos
    refine ⟨k,?_⟩
    rw [hk _ ho ha,show circle 0 1 = Corner.flip by
      funext z
      simp only [circle,sub_zero,one_pow,one_smul,zero_add]]
  rw [hd] at he
  obtain ⟨_,hm⟩ := he
  exact hm

theorem horizontal (hc : Circles G) (hz : z ≠ 0) :
    Carries G (inversion h).image (plane z) (plane (Corner.flip z)) := by
  intro B ho hb
  obtain ⟨r,hr,hs⟩ := exists_small_develop ho hb
  let C := ball (Corner.flip z) r \ {0}
  have hC : IsOpen C := isOpen_ball.sdiff isClosed_singleton
  have hc₀ : 0 ∉ C := fun hx => hx.2 rfl
  let A := Corner.flip ⁻¹' C
  have hA : IsOpen A := Corner.isOpen_flip hC hc₀
  have ha : 0 ∉ A := by
    change Corner.flip 0 ∉ C
    rwa [Corner.flip_zero]
  have hz' : z ∈ A := ⟨mem_ball_self hr,Corner.flip_ne hz⟩
  refine ⟨develop A,isOpen_develop hA,show z ∈ plane ⁻¹' develop A by rwa [plane_develop],?_⟩
  rw [← planeNet_open _ hA,planar h hc hA ha]
  have hi : Corner.flip '' A ⊆ ball (Corner.flip z) r :=
    image_subset_iff.mpr fun _ hx => hx.1
  refine (planeNet_monotone G.net hi).trans ?_
  rw [planeNet_open _ isOpen_ball]
  exact G.net.mono hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end
