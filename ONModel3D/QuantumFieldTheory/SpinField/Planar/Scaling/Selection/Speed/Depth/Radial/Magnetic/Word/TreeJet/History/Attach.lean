module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.History.Private

/-! A private bottom record may overlap the inputs of every higher observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Finset
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m b c n : ℕ} {K : Channel (width m) A} {S T : Finset Site}

theorem Sensed.attach {F : (↥S → A) → I → ℝ} (h : Sensed K b n F)
    (ht : T ⊆ S) {G : (↥T → A) → J → ℝ} (hg : privateLaw G) (hb : b + T.card ≤ c) :
    Sensed K c n (S := S) (I := I × J) (fun x a => F x a.1 * G (project ht x) a.2) := by
  have hc {U : Finset Site} (h : U.card ≤ b) : (U ∪ T).card ≤ c :=
    (card_union_le ..).trans ((Nat.add_le_add h (le_refl _)).trans hb)
  cases n with
  | zero =>
    rw [Sensed] at h ⊢
    obtain ⟨U,u,hu,f,hf,rfl⟩ := h
    exact ⟨U ∪ T,union_subset u ht,hc hu,_,
      privateLaw.pair subset_union_left subset_union_right hf hg,rfl⟩
  | succ n =>
    rw [Sensed] at h ⊢
    obtain ⟨U,u,hu,R,r,X,hX,P,hP,f,hf,rfl⟩ := h
    refine ⟨U ∪ T,union_subset u ht,hc hu,R,r,X,hX,P,hP.widen ((Nat.le_add_right ..).trans hb),
      (fun z x j => f z (project subset_union_left x) j.1 * G (project subset_union_right x) j.2),
      (fun z => privateLaw.pair subset_union_left subset_union_right (hf z) hg),?_⟩
    funext x j
    simp only [sum_mul,mul_assoc]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
