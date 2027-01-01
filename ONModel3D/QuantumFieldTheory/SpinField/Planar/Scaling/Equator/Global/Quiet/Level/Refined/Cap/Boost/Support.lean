module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Chain
import Mathlib.Tactic.Linarith

/-! A circle through the chart pole removes that point from the
disk cover. All remaining small disks have the same physical motion,
so their full algebra fits in the double cone. -/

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

open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Geometry.Wedge (conjugate_le)
open UniqueCFT.Geometry.Pulse (plane develop exists_small_develop isOpen_develop plane_develop)
open Corner (Circles)
open Twist
open Metric Set

variable (K : Kinematics G) (S : Space G T V) (h : Speed G T) {A : Set ℂ} {L : ℝ}

include K S

theorem support (hc : Circles G) (hm : Seamless (planeNet G.net))
    (hs : |σ| = 1) (hu : 0 < u) (hw : 0 < w) (a : ℝ) (ho : IsOpen A)
    (ha : ∀ z ∈ A, ‖z‖ < 1 ∧
      Sheet.boost σ w (Fan.point a) (Sheet.inverse σ u z) ∈ Sheet.cone r) :
    conjugate (motion h V σ u w a) (planeNet G.net A) ≤ disk G r := by
  have hb : A ⊆ ball 0 1 := fun z hz => mem_ball_zero_iff.mpr (ha z hz).1
  refine conjugate_le.mpr (hm.cover 1 one_pos A ho (isBounded_ball.subset hb) 1 _ ?_)
  intro z hz
  have hz₀ : z ≠ 0 := fun he => hz.2 (by simp [he])
  obtain ⟨hi,hc'⟩ := ha z hz.1
  obtain ⟨B,hB,hz',hle⟩ := neighborhood K S h hc hs hu hw a hz₀ hi hc'
  have hx : plane z ∈ develop A := show z ∈ plane ⁻¹' develop A by
    rw [plane_develop]
    exact hz.1
  obtain ⟨d,hd,hs'⟩ := exists_small_develop (hB.inter (isOpen_develop ho)) ⟨hz',hx⟩
  refine ⟨d,hd,?_,?_⟩
  · have hi' : develop (ball z d) ⊆ develop A := hs'.trans inter_subset_right
    rw [← plane_develop A,← plane_develop (ball z d)]
    exact preimage_mono hi'
  rw [planeNet_open _ isOpen_ball]
  exact (G.net.mono (hs'.trans inter_subset_left)).trans (conjugate_le.mp hle)

theorem band (hc : Circles G) (hm : Seamless (planeNet G.net))
    (hs : |σ| = 1) (hu : 0 < u) (hw : 0 < w) (a : ℝ) (ho : IsOpen A)
    (ha : ∀ z ∈ A, Sheet.Band u w L (Fan.point a) z) :
    conjugate (motion h V σ u w a) (planeNet G.net A) ≤ disk G (Sheet.size L*w) := by
  refine support K S h hc hm hs hu hw a ho fun z hz => ⟨?_,(ha z hz).contains hs⟩
  linarith only [(ha z hz).inside,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end
