module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Splice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Shell

/-! Recenter the weak splice at the actual mother site. The predictor is a function of precisely the terminal ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Finset Critical Reference
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Local Strict window window_iff)
open Carrier (inside splice discrepancy border)
open Meet.Reading (project)
open Meet.Mixing (mean)
local notation "LettersOn" => Chain.Scale.Report.Gain.Trace.Pattern
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {V W S : Finset Site}

open Chain.Scale.Report.Gain.Trace (Inside crop moved_sum inside_box)
open Joining.Passage (Annular)
variable {H N : ℕ} {u : Site} {c D : ℝ}

def recenter (u : Site) (H : ℕ) (y : LettersOn A (Survey.ring u H)) :
    LettersOn A (box H \ box (H/2)) :=
  fun i => y ⟨u + i.val,mem_image.mpr ⟨i.val,i.property,rfl⟩⟩

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem recenter_crop (h : Inside V u N) (hr : Survey.ring u H ⊆ V)
    (hv : box H ⊆ box N) (x : LettersOn A (box N)) :
    recenter u H (project hr (crop h x)) = project sdiff_subset (project hv x) := by
  funext i
  exact congrArg x (Subtype.ext (neg_add_cancel_left u i.val))

variable [Nonempty A]

theorem crown (hp : Strict p) (hh : Homogeneous p) (ha : Annular p c D)
    (hH : 4 ≤ H) (hr : Survey.ring u H ⊆ V)
    {F : LettersOn A V → ℝ} (hF : Local (window H u) F) (hf : ∀ x, |F x| ≤ 1) :
    ∃ r : LettersOn A (Survey.ring u H) → ℝ, (∀ y, |r y| ≤ 1) ∧
      ∀ G : LettersOn A V → ℝ, Local (V \ window (H/2) u) G → (∀ x, |G x| ≤ 1) →
        |mean p V (fun x => F x * G x) -
          mean p V (fun x => r (project hr x) * G x)| ≤ D * Real.exp (-(c*H)) := by
  obtain ⟨N,_,h⟩ := inside_box V u H
  have hn : H ≤ H+N := Nat.le_add_right _ _
  have hv := Cut.box_subset hn
  have ht : Inside V u (H+N) := fun i hi => Cut.box_subset (Nat.le_add_left _ _) (h i hi)
  have h₁ : Local (box H) (F ∘ crop ht) :=
    fun x y he => hF _ _ fun i hi => he ⟨_,ht _ i.property⟩ (window_iff.mp hi)
  obtain ⟨r,hr',he⟩ := weak_splice hv (Cut.box_subset (Nat.div_le_self H 2)) hp h₁ (fun _ => hf _)
  refine ⟨r ∘ recenter u H,fun _ => hr' _,fun G hG hg => ?_⟩
  have h₂ : Local (box (H+N) \ box (H/2)) (G ∘ crop ht) := by
    intro x y hxy
    refine hG _ _ fun i hi => hxy ⟨_,ht _ i.property⟩ (mem_sdiff.mpr ⟨ht _ i.property,?_⟩)
    exact fun h' => (mem_sdiff.mp hi).2 (window_iff.mpr h')
  have hd := (he _ h₂ (fun _ => hg _)).trans (ha (by omega : 3*(H/2) ≤ 2*H) hH hn)
  unfold mean
  rw [← moved_sum hh ht,← moved_sum hh ht]
  simp only [Function.comp_apply,recenter_crop ht hr hv]
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
