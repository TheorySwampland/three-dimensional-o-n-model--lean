module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Action
import Mathlib.Tactic.Linarith

/-! Local changes of spherical frame on the physical plane. Both
directions preserve the coordinates and transport every open patch
in the chord ball of radius 1/100. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc.Frame

open Set
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_mul conjugate_inv)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Move (G : Ground H) (ξ : ℝ → H) (f g : Frame) where
  send : ℂ → ℂ
  back : ℂ → ℂ
  maps : MapsTo send (f.disk (1/100)) (g.disk (1/100))
  returns : MapsTo back (g.disk (1/100)) (f.disk (1/100))
  left : LeftInvOn back send (f.disk (1/100))
  right : LeftInvOn send back (g.disk (1/100))
  base : ∀ z ∈ f.disk (1/100), ⟪g.base,stereo (send z)⟫ = ⟪f.base,stereo z⟫
  normal : ∀ z ∈ f.disk (1/100), ⟪g.normal,stereo (send z)⟫ = ⟪f.normal,stereo z⟫
  tangent : ∀ z ∈ f.disk (1/100), ⟪g.tangent,stereo (send z)⟫ = ⟪f.tangent,stereo z⟫
  opened : ∀ {A}, IsOpen A → A ⊆ f.disk (1/100) → IsOpen (send '' A)
  inverse_open : ∀ {A}, IsOpen A → A ⊆ g.disk (1/100) → IsOpen (back '' A)
  unitary : Motion H
  vacuum : unitary G.vacuum = G.vacuum
  source : ∀ T, unitary (ξ T) = ξ T
  image : ∀ {A}, IsOpen A → A ⊆ f.disk (1/100) →
    conjugate unitary (planeNet G.net A) = planeNet G.net (send '' A)

namespace Move

variable {G : Ground H} {ξ : ℝ → H} {f g h : Frame}

def symm (m : Move G ξ f g) : Move G ξ g f where
  send := m.back
  back := m.send
  maps := m.returns
  returns := m.maps
  left := m.right
  right := m.left
  base z hz := by simpa only [m.right hz] using (m.base _ (m.returns hz)).symm
  normal z hz := by simpa only [m.right hz] using (m.normal _ (m.returns hz)).symm
  tangent z hz := by simpa only [m.right hz] using (m.tangent _ (m.returns hz)).symm
  opened := m.inverse_open
  inverse_open := m.opened
  unitary := m.unitary⁻¹
  vacuum := (congrArg m.unitary.symm m.vacuum.symm).trans (m.unitary.symm_apply_apply _)
  source T := (congrArg m.unitary.symm (m.source T).symm).trans (m.unitary.symm_apply_apply _)
  image ho hs := by
    have he := m.image (m.inverse_open ho hs) (m.returns.mono_left hs).image_subset
    rw [m.right.image_image' hs] at he
    rw [← he,conjugate_inv]

def trans (m : Move G ξ f g) (n : Move G ξ g h) : Move G ξ f h where
  send := n.send ∘ m.send
  back := m.back ∘ n.back
  maps := n.maps.comp m.maps
  returns := m.returns.comp n.returns
  left := m.left.comp n.left m.maps
  right := n.right.comp m.right n.returns
  base z hz := (n.base _ (m.maps hz)).trans (m.base _ hz)
  normal z hz := (n.normal _ (m.maps hz)).trans (m.normal _ hz)
  tangent z hz := (n.tangent _ (m.maps hz)).trans (m.tangent _ hz)
  opened ho hs := by
    rw [image_comp]
    exact n.opened (m.opened ho hs) (m.maps.mono_left hs).image_subset
  inverse_open ho hs := by
    rw [image_comp]
    exact m.inverse_open (n.inverse_open ho hs) (n.returns.mono_left hs).image_subset
  unitary := n.unitary * m.unitary
  vacuum := (congrArg n.unitary m.vacuum).trans n.vacuum
  source T := (congrArg n.unitary (m.source T)).trans (n.source T)
  image ho hs := by
    rw [conjugate_mul,m.image ho hs,image_comp]
    exact n.image (m.opened ho hs) (m.maps.mono_left hs).image_subset

theorem distance (m : Move G ξ f g) {z : ℂ} (hz : z ∈ f.disk (1/100)) :
    ‖stereo (m.send z) - g.base‖ = ‖stereo z - f.base‖ := by
  have h := congrArg (fun s : ℝ => 1-s) (m.base z hz)
  rw [chord g.norm_base (stereo_unit _),
    chord f.norm_base (stereo_unit _)] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [h])

theorem score (m : Move G ξ f g) {z : ℂ} (hz : z ∈ f.disk (1/100)) (a : ℝ) :
    g.score a (stereo (m.send z)) = f.score a (stereo z) := by
  rw [score_eq,score_eq,m.base _ hz,m.normal _ hz]

end Move
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc.Frame
end
