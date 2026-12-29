module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Pole.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In the rotated coordinates the pole has two genuine annular
cross sections, one in each component of the common base. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price.Pole

open Set Metric Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open ArcLoop (Gap long₁ long₂)

variable {S : Finset Sweep.Site → ℝ} {R r : ℝ} {z : ℂ}

theorem pull (hs : TranslationInvariant S) : Rim.Move.Pull S frame :=
  Rim.Move.pull_rigid hs ⟨0,Circle.exp (-(π/4)),fun _ => (zero_add _).symm⟩

private theorem cover (h : Gap (R+r) r) :
    frame z ∈ long₁ (R+r) r ∪ long₂ (R+r) r ↔ R < ‖z‖ ∧ ‖z‖ < R+2*r := by
  rw [h.cover,mem_sdiff,mem_ball,mem_closedBall,dist_zero_right,not_le,frame,
    LinearIsometryEquiv.norm_map,add_sub_cancel_right,show R+r+r = R+2*r by ring,and_comm]

theorem shape (hs : TranslationInvariant S) (hr : 0 < r) (hR : r ≤ R) (hu : R ≤ 2*r) :
    Shape R r (1/8) True (frame ⁻¹' (long₂ (R+r) r \ long₁ (R+r) r))
      (frame ⁻¹' (long₁ (R+r) r ∩ long₂ (R+r) r))
      (frame ⁻¹' (long₁ (R+r) r \ long₂ (R+r) r)) := by
  have h : Gap (R+r) r := ⟨hr,by linarith only [hr,hR]⟩
  have hd : 2*r ≤ R+r := by linarith only [hR]
  have h₁ : Sweep.Window (long₁ (R+r) r) := ArcLoop.window ..
  have h₂ : Sweep.Window (long₂ (R+r) r) := ArcLoop.window ..
  have hp := pull hs
  refine ⟨hr,hR,hu,by norm_num,hp.bounded (h₂.sdiff h₁),hp.bounded (h₁.inter h₂),
    hp.bounded (h₁.sdiff h₂),disjoint_left.mpr (fun _ ha hb => ha.2 hb.1),
    disjoint_left.mpr (fun _ ha hb => ha.2 hb.2),?_,
    fun _ ha => right hr hd ha,fun _ ht => left hr hd ht,?_⟩
  · intro z hz
    have hz' : frame z ∈ long₂ (R+r) r := hz.elim (fun x => x.1) (fun x => x.2)
    exact ((cover h).mp (Or.inr hz')).2.le.trans (by linarith only [hu])
  intro z hz
  refine ⟨fun hx => ⟨((cover h).mp (Or.inl hx.1)).1,
    ((cover h).mp (Or.inr hx.2)).2,Or.inr trivial⟩,?_⟩
  rintro ⟨hl,hh,_⟩
  have hm := (cover h (z := z)).mpr ⟨hl,hh⟩
  rcases hm with h₁ | h₂
  · refine ⟨h₁,by_contradiction fun hh' => ?_⟩
    exact (abs_lt.mp hz).1.not_ge (left hr hd ⟨h₁,hh'⟩)
  refine ⟨by_contradiction fun hh' => ?_,h₂⟩
  exact (abs_lt.mp hz).2.not_ge (right hr hd ⟨h₂,hh'⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price.Pole
end
