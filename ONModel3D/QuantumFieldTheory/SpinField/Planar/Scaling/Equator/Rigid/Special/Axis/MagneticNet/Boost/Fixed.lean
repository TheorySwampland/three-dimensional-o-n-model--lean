module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Boost.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Transport
import UniqueCFT.Geometry.Pulse.DevelopBasis

/-! Exterior patches whose fixed operators commute with the transported disk algebra. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Set Metric
open QFTInfra.Foundation.Minkowski
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Pulse (develop exists_small_develop isOpen_develop)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The inverse transport of a fixed operator in a sufficiently small exterior
patch belongs to a wedge spacelike to the inverse image of the disk. -/
theorem fixed_patch (G : Ground H) (D : Subgroup (Motion H)) {r : ℝ} (hr : 0 < r)
    (B : Motion H)
    (hfixed : ∀ p L (hL : IsProperOrthochronous L) (Y : H →L[ℂ] H),
      (Y ∈ G.net.alg (wedge p L hL) ∧ ∀ u : D, u.val.conjStarAlgEquiv Y = Y) ↔
      (B.conjStarAlgEquiv Y ∈ G.net.alg (boost r '' wedge p L hL) ∧
        ∀ u : D, u.val.conjStarAlgEquiv (B.conjStarAlgEquiv Y) = B.conjStarAlgEquiv Y))
    {d : ℝ} (hd : 0 < d) {x : ℂ} (hx : x ∈ (closedBall (0 : ℂ) d)ᶜ) :
    ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧ Bornology.IsBounded V ∧
      ∀ Y ∈ G.net.alg (develop V), (∀ u : D, u.val.conjStarAlgEquiv Y = Y) →
        Y ∈ (conjugate B (G.net.alg (boost r ⁻¹' develop (ball (0 : ℂ) d)))).commutant := by
  obtain ⟨p,L,hL,hxW,hspace⟩ := separating_wedge hd hx
  obtain ⟨s,hs,hsub⟩ := exists_small_develop (wedge_open p L hL) hxW
  obtain ⟨q,A,hA,he⟩ := boosted_wedge (inv_pos.mpr hr) p L hL
  have hround : boost r '' wedge q A hA = wedge p L hL := by
    rw [← he, image_image]
    have hi (w : Point) : boost r (boost r⁻¹ w) = w := by
      simpa only [inv_inv] using boost_inv (inv_pos.mpr hr) w
    simp only [hi, image_id']
  let U := boost r ⁻¹' develop (ball (0 : ℂ) d)
  have hU : IsOpen U := (isOpen_develop isOpen_ball).preimage (continuous_boost r)
  have hlocal : G.net.alg (wedge q A hA) ≤ (G.net.alg U).commutant := by
    apply G.locality U (wedge q A hA) hU (wedge_open q A hA)
    intro z hz w hw
    have hz' : boost r z ∈ develop (ball (0 : ℂ) d) := hz
    have hw' : boost r w ∈ wedge p L hL := hround ▸ mem_image_of_mem (boost r) hw
    have h := hspace _ hz' _ hw'
    simp only [spacelike, boost, ← sub_div, ← mul_sub, ← mul_assoc,
      div_mul_cancel₀ _ hr.ne'] at h
    exact h
  refine ⟨ball x s,isOpen_ball,mem_ball_self hs,isBounded_ball,?_⟩
  intro Y hY hDY
  rw [conjugate_commutant, mem_conjugate]
  apply hlocal
  apply ((hfixed q A hA (B.conjStarAlgEquiv.symm Y)).mpr ?_).1
  rw [StarAlgEquiv.apply_symm_apply, hround]
  exact ⟨G.net.mono hsub hY,hDY⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
