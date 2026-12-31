module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Estimate
import Mathlib.Topology.Algebra.GroupWithZero

/-! Extend the quarter-turn covariance from bounded open sets
to a half-plane with bounded local changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Metric Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_mono conjugate_inv)

def quarterTurn := Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero

theorem quarter_real (z : ℂ) : (quarterTurn z).re = -z.im := by
  change (Complex.I*z).re = _
  simp

theorem quarter_imag (z : ℂ) : (quarterTurn z).im = z.re := by
  change (Complex.I*z).im = _
  simp

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {P Q Z : Set ℂ}

local notation "𝓜" => planeNet G.net

theorem quarter_action (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) :
    ∃ U : Motion H, (∀ t, U (ξ t) = ξ t) ∧
      ∀ A : Set ℂ, IsOpen A → conjugate U (𝓜 A) = 𝓜 (quarterTurn '' A) := by
  let c : Circle := ⟨Complex.I,mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  obtain ⟨U,_,hs,hi⟩ := axial_action hr c
  refine ⟨U,hs,fun A ha => ?_⟩
  let D := fun n : ℕ => A ∩ ball 0 (n:ℝ)
  have hm : Monotone D := fun _ _ h => inter_subset_inter_right _ (ball_subset_ball
    (Nat.cast_le.mpr h))
  have ho (n : ℕ) : IsOpen (D n) := ha.inter isOpen_ball
  have he : ⋃ n, D n = A := by
    unfold D
    rw [← inter_iUnion,iUnion_ball_nat,inter_univ]
  have hh (n : ℕ) : conjugate U (𝓜 (D n)) = 𝓜 (quarterTurn '' D n) :=
    hi _ (ho n) (isBounded_ball.subset inter_subset_right)
  apply le_antisymm
  · have hu : 𝓜 A ≤ conjugate U⁻¹ (𝓜 (quarterTurn '' A)) := by
      conv_lhs => rw [← he]
      apply planeNet_openLimit G.net D hm ho
      intro n
      have h₁ := conjugate_mono U⁻¹ (m.planar.isotone
        (image_mono (f := quarterTurn) (show D n ⊆ A from inter_subset_left)))
      rwa [← hh,conjugate_inv] at h₁
    have heq := conjugate_inv U⁻¹ (𝓜 (quarterTurn '' A))
    rw [inv_inv] at heq
    exact (conjugate_mono U hu).trans_eq heq
  conv_lhs => rw [← he,image_iUnion]
  refine planeNet_openLimit G.net _ (fun _ _ h => image_mono (hm h))
    (fun n => quarterTurn.isOpenMap _ (ho n)) _ ?_
  intro n
  rw [← hh]
  exact conjugate_mono U (m.planar.isotone inter_subset_left)

theorem quarter_charge (m : Seamless 𝓜) (hr : Corner.Rotations G ξ)
    (v : Vacuum (ξ T)) (hp : IsOpen P) (hq : IsOpen Q) (hz : IsOpen Z) :
    chargeAt (ξ T) (𝓜 P) (𝓜 Q) (𝓜 Z) =
      chargeAt (ξ T) (𝓜 (quarterTurn '' P)) (𝓜 (quarterTurn '' Q)) (𝓜 (quarterTurn '' Z)) := by
  obtain ⟨U,hU,hu⟩ := quarter_action m hr
  rw [← chargeAt_fixed U v.unit (hU T) (𝓜 P) (𝓜 Q) (𝓜 Z),hu P hp,hu Q hq,hu Z hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
