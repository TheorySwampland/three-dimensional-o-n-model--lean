module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.View
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The initial window is centred on the tangent line. Its rim
is another plane section of the sphere. Anchor the two choices
inside it and place the larger frame around the pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Set Metric Biarc
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped RealInnerProductSpace

namespace Tent

def window (f : Frame) (x L : ℝ) := {z : ℂ | ‖stereo z-center f x‖ < 2*L}

variable {f k j : Frame} {α β x L : ℝ} {z : ℂ} {Y : Set Space}

theorem window_open (f : Frame) (x L : ℝ) : IsOpen (window f x L) :=
  isOpen_lt (stereo_continuous.sub continuous_const).norm continuous_const

theorem window_rim {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} (m : Seamless (planeNet G.net)) (hr : Corner.Rotations G ξ)
    (f : Frame) (x L : ℝ) : Seam (planeNet G.net) (frontier (window f x L)) := by
  have hn : center f x ≠ 0 := by
    intro he
    have hh : ⟪f.base,center f x⟫ = 1 := by
      rw [center,inner_add_right,real_inner_smul_right,f.bt,f.bb,mul_zero,add_zero]
    rw [he,inner_zero_right] at hh
    exact zero_ne_one hh
  refine (spherical m hr hn ((‖center f x‖^2+1-(2*L)^2)/2)).mono m ?_ isClosed_frontier
  intro z hz
  have hi : ‖stereo z-center f x‖ = 2*L :=
    frontier_lt_subset_eq (stereo_continuous.sub continuous_const).norm continuous_const hz
  rw [norm_sub_rev] at hi
  have hh := norm_sub_sq_real (center f x) (stereo z)
  rw [stereo_unit,hi] at hh
  change ⟪center f x,stereo z⟫ = _
  linarith only [hh]

theorem small_chart (f : Frame) (hz : ‖stereo z-north‖ < outer/3) :
    z ∈ ball 0 outer := by
  have hi := Strong.Hinge.axial_bound f (l := outer/3) (z := z)
    (by norm_num [outer]) hz
  exact mem_ball_zero_iff.mpr (by unfold outer at *; linarith only [hi])

namespace Data

variable (h : Data f α β x L)
include h

theorem near (hz : z ∈ window f x L) : ‖stereo z-f.base‖ ≤ 10^9*L := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (center f x) _).trans ?_
  rw [center_base]
  linarith only [show ‖stereo z-center f x‖ < 2*L from hz,h.start,h.length.1]

theorem enclosed : window f x L ⊆ ball 0 outer := by
  intro z hz
  refine small_chart f ((norm_sub_le_norm_sub_add_norm_sub _ f.base _).trans_lt ?_)
  unfold outer
  linarith only [h.near hz,h.pole,h.length.2]

theorem large : f.disk arm ⊆ ball 0 outer := by
  intro z hz
  refine small_chart f ((norm_sub_le_norm_sub_add_norm_sub _ f.base _).trans_lt ?_)
  change ‖stereo z-f.base‖ < arm at hz
  unfold arm outer at hz
  unfold outer
  linarith only [hz,h.pole]

theorem choose :
    ∃ k j, Choice f k α β (x-1*(L/32)) L 1 ∧ Choice f j β α (x-(-1)*(L/32)) L (-1) := by
  have hi := abs_le.mp h.start
  obtain ⟨k,hk⟩ := choose_forward h.roof h.gap.ne' (y := x-1*(L/32))
    (abs_le.mpr (by constructor <;> linarith only [hi.1,hi.2,h.length.1])) h.length f
  obtain ⟨j,hj⟩ := choose_backward h.floor h.gap.ne (y := x-(-1)*(L/32))
    (abs_le.mpr (by constructor <;> linarith only [hi.1,hi.2,h.length.1])) h.length f
  exact ⟨k,j,hk,hj⟩

theorem connect (hk : Choice f k α β (x-1*(L/32)) L 1)
    (hj : Choice f j β α (x-(-1)*(L/32)) L (-1)) :
    Relay k j L (4*outer) (chip L) := by
  have hl := h.length.1
  refine ⟨by unfold chip; positivity,by unfold chip; linarith only [hl],
    by unfold outer; linarith only [h.length.2],by norm_num [outer],?_,?_⟩
  · have h₁ := shifted_distance f x (x-1*(L/32)) k.base
    have h₂ := shifted_distance f x (x-(-1)*(L/32)) j.base
    rw [sub_sub_cancel,abs_of_pos (by linarith only [hl] : 0 < 1*(L/32))] at h₁
    rw [sub_sub_cancel,abs_of_neg (by linarith only [hl] : -1*(L/32) < 0)] at h₂
    refine (norm_sub_le_norm_sub_add_norm_sub _ (center f x) _).trans ?_
    rw [norm_sub_rev (center f x)]
    linarith only [h₁,h₂,hk.near,hj.near,hl]
  have h₁ := hk.tangent
  have h₂ := hj.tangent
  rw [one_smul] at h₁
  rw [neg_smul,one_smul] at h₂
  have hh : k.tangent+j.tangent =
      (k.tangent-f.tangent)+(j.tangent- -f.tangent) := by abel
  rw [hh]
  exact (norm_add_le ..).trans (by linarith only [h₁,h₂,h.length.2])

theorem pair (hk : Choice f k α β (x-1*(L/32)) L 1)
    (hj : Choice f j β α (x-(-1)*(L/32)) L (-1))
    (hy : View f α β x L Y)
    (hn : Disjoint (stereo ⁻¹' (patch f α β x L).below) (stereo ⁻¹' Y)) :
    Pair (patch f α β x L) Y (window f x L) k j L (4*outer) outer
      (turn L) (chip L) (width L) α β := by
  refine ⟨h.connect hk hj,h.first hk hy,h.last hj hy,h.upright,by norm_num [outer],
    ?_,h.enclosed,?_,by norm_num [outer],?_,hn⟩
  · intro z hz
    have hi := shifted_distance f x (x-1*(L/32)) k.base
    rw [sub_sub_cancel,abs_of_pos (by linarith only [h.length.1] : 0 < 1*(L/32))] at hi
    exact (norm_sub_le_norm_sub_add_norm_sub _ k.base _).trans_lt
      (by linarith only [show ‖stereo z-k.base‖ < L from hz,hi,hk.near,h.length.1])
  · refine (norm_sub_le_norm_sub_add_norm_sub _ f.base _).trans ?_
    unfold outer
    linarith only [hj.base,h.pole,h.length.2]
  exact fun _ hz => (hy.near _ hz).trans_lt (by linarith only [h.length.1])

end Data
end Tent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
