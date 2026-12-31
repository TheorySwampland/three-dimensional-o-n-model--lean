module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Turn.Normal
import Mathlib.Tactic.Linarith

/-! Transport both interior and exterior facing conditions. The
inverse image is only used inside the small disk where the two
charts are mutual inverses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Turn

open Real Set Biarc
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {f k j : Frame}
    {a b h L : ℝ} {e : Bool} {N U : Set ℂ} {z : ℂ}

theorem same_profile (m : Frame.Move G ξ f j) (hk : k.base = f.base)
    (hz : z ∈ f.disk (1/100)) (a b : ℝ) :
    profile j (place hk j) a b (stereo (m.send z)) = profile f k a b (stereo z) := by
  have hn : (place hk j).score a (stereo (m.send z)) = k.score a (stereo z) := by
    rw [Frame.score_eq,Frame.score_eq,hk,normal_coeff hk]
    simp only [place,inner_add_left,real_inner_smul_left,m.base _ hz,m.normal _ hz,m.tangent _ hz]
  rw [profile,profile,hn,m.score hz,m.tangent _ hz]

theorem mem_send (m : Frame.Move G ξ f j) (hn : N ⊆ f.disk (1/100))
    (hz : z ∈ j.disk (1/100)) : z ∈ m.send '' N ↔ m.back z ∈ N := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [m.left (hn hy)]
  exact fun h => ⟨_,h,m.right hz⟩

theorem image (m : Frame.Move G ξ f j) (hk : k.base = f.base) (hL : 2*L ≤ 1/100)
    (d : Facing f k a b h L e N U) :
    Facing j (place hk j) a b h L e (m.send '' N) (m.send '' U) := by
  have hi (g : Frame) : g.disk (2*L) ⊆ g.disk (1/100) := fun _ hz => lt_of_lt_of_le hz hL
  have hu := d.inside.trans (hi f)
  have hn := d.nested.trans hu
  have inv {w : ℂ} (hw : w ∈ j.disk (2*L)) :
      m.back w ∈ f.disk (2*L) ∧
      ‖stereo (m.back w)-f.base‖ = ‖stereo w-j.base‖ ∧
      profile f k a b (stereo (m.back w)) = profile j (place hk j) a b (stereo w) ∧
      f.score b (stereo (m.back w)) = j.score b (stereo w) := by
    have hs := hi j hw
    have hh := m.symm.distance hs
    refine ⟨lt_of_eq_of_lt hh hw,hh,?_,m.symm.score hs b⟩
    rw [← same_profile m hk (m.returns hs),m.right hs]
  refine ⟨m.opened d.lower hn,m.opened d.upper hu,image_mono d.nested,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact lt_of_eq_of_lt (m.distance (hu hy)) (d.inside hy)
  · intro w hw ht hs
    obtain ⟨hz,h₁,h₂,_⟩ := inv hw
    exact (mem_send m hn (hi j hw)).mpr (d.positive _ hz (h₁.symm ▸ ht) (by rw [h₂]; exact hs))
  · intro w hw ht hs
    obtain ⟨hz,h₁,h₂,_⟩ := inv hw
    rw [mem_send m hu (hi j hw)]
    exact d.negative _ hz (by rw [h₁]; exact ht) (by rw [h₂]; exact hs)
  · intro w hw ht hs
    obtain ⟨hz,h₁,_,h₂⟩ := inv hw
    exact (mem_send m hn (hi j hw)).mpr
      (d.inner _ hz (by rw [h₁]; exact ht) (by rw [h₂]; exact hs))
  intro w hw ht hs
  obtain ⟨hz,h₁,_,h₂⟩ := inv hw
  rw [mem_send m hu (hi j hw)]
  exact d.outer _ hz (by rw [h₁]; exact ht) (by rw [h₂]; exact hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Turn
end
