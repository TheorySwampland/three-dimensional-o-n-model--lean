module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Account
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed test on the open side of the patch contains every
missing piece up to four removable circles. Its rim is removable
as well, including the two height cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Metric Real Biarc
open Refined.Cell (Seam rim_inter rim_union)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped RealInnerProductSpace

namespace Tent

variable {f : Frame} {α β x L : ℝ} {z : ℂ} {p : Patch}

def edge (a : Support) := {z : ℂ | ⟪a.pole,stereo z⟫ = a.cut}
def rim (p : Patch) := (edge p.floor ∪ edge p.roof) ∪ (edge p.left ∪ edge p.right)

def slab (f : Frame) (a L : ℝ) := {y : Space | |f.score a y| < width L}
def tube (f : Frame) (α β x L : ℝ) :=
  ball (center f x) (L/10000) ∩ (slab f β L ∩ slab f α L)
def screen (f : Frame) (α β x L : ℝ) :=
  (patch f α β x L).above ∩ tube f α β x L

theorem slab_open (f : Frame) (a L : ℝ) : IsOpen (slab f a L) :=
  isOpen_lt (continuous_const.sub (continuous_const.inner continuous_id)).abs continuous_const

theorem screen_open (f : Frame) (α β x L : ℝ) : IsOpen (screen f α β x L) :=
  (patch f α β x L).above_open.inter
    (isOpen_ball.inter ((slab_open _ _ _).inter (slab_open _ _ _)))

theorem view (f : Frame) (α β x L : ℝ) : View f α β x L (screen f α β x L) := by
  refine ⟨?_,fun _ hz => le_of_lt hz.2.2.1,fun _ hz => le_of_lt hz.2.2.2⟩
  intro y hz
  rw [← dist_eq_norm]
  exact (mem_ball.mp hz.2.1).le

theorem no_edge {a : Support} (h : z ∉ edge a) (hn : stereo z ∉ a.lower) :
    stereo z ∈ a.reverse.lower := by
  rw [Support.mem_reverse,Support.score]
  exact sub_neg.mpr (lt_of_le_of_ne (sub_nonpos.mp (le_of_not_gt hn)) (Ne.symm h))

theorem missing (hr : z ∉ rim p) (hn : stereo z ∉ p.below) : stereo z ∈ p.above := by
  refine ⟨no_edge (fun h => hr (.inl (.inl h))) (fun h => hn (.inl h)),?_⟩
  by_cases h : stereo z ∈ p.roof.lower
  · right
    by_cases h' : stereo z ∈ p.left.lower
    · exact .inr (no_edge (fun h => hr (.inr (.inr h))) (fun h'' => hn (.inr ⟨h,h',h''⟩)))
    exact .inl (no_edge (fun h => hr (.inr (.inl h))) h')
  exact .inl (no_edge (fun h => hr (.inl (.inr h))) h)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}

local notation "𝓜" => planeNet G.net

theorem slab_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (f : Frame) (a L : ℝ) :
    Seam 𝓜 (frontier (stereo ⁻¹' slab f a L)) := by
  have hp : f.pole a ≠ 0 := by
    intro he
    have hh := f.pole_dot a a
    rw [he,inner_zero_left] at hh
    linarith only [hh,mul_self_nonneg a]
  refine ((spherical m hr hp (a-width L)).union (spherical m hr hp (a+width L))).mono
    m ?_ isClosed_frontier
  intro z hz
  have he : |a-⟪f.pole a,stereo z⟫| = width L := frontier_lt_subset_eq
    (continuous_const.sub (continuous_const.inner stereo_continuous)).abs continuous_const hz
  rcases (abs_eq (by unfold width; positivity : 0 ≤ width L)).mp he with h|h
  · exact .inl (show ⟪f.pole a,stereo z⟫ = a-width L by linarith only [h])
  exact .inr (show ⟪f.pole a,stereo z⟫ = a+width L by linarith only [h])

namespace Data

variable (h : Data f α β x L)
include h

theorem seams (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) :
    Seam 𝓜 (rim (patch f α β x L)) ∧ Seam 𝓜 (frontier (stereo ⁻¹' screen f α β x L)) := by
  let p := patch f α β x L
  obtain ⟨_,_,hk,_⟩ := h.choose
  have hh := h.first_visible hk
  have hi (a : Support) (ha : a.pole ≠ 0) :
      Seam 𝓜 (edge a) ∧ Seam 𝓜 (frontier (stereo ⁻¹' a.reverse.lower)) :=
    ⟨spherical m hr ha _,a.reverse.seam m hr (neg_ne_zero.mpr ha)⟩
  obtain ⟨hf,hf'⟩ := hi p.floor hh.floor.pole
  obtain ⟨hu,hu'⟩ := hi p.roof hh.roof.pole
  obtain ⟨hl,hl'⟩ := hi p.left hh.left.pole
  obtain ⟨hs,hs'⟩ := hi p.right hh.right.pole
  refine ⟨(hf.union hu).union (hl.union hs),?_⟩
  have hp : Seam 𝓜 (frontier (stereo ⁻¹' p.above)) :=
    rim_inter m hf' (rim_union m hu' (rim_union m hl' hs'))
  have ht : stereo ⁻¹' ball (center f x) (L/10000) = window f x (L/20000) := by
    ext z
    rw [mem_preimage,mem_ball,dist_eq_norm,window,mem_ofPred_eq,
      show 2*(L/20000) = L/10000 by ring]
  rw [screen,tube,preimage_inter,preimage_inter,preimage_inter,ht]
  exact rim_inter m hp (rim_inter m (window_rim m hr _ _ _)
    (rim_inter m (slab_rim m hr _ _ _) (slab_rim m hr _ _ _)))

end Data
end Tent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
