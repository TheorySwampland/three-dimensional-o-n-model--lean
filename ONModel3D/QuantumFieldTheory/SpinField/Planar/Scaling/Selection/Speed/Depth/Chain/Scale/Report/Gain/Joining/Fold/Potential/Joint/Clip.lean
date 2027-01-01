module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Commutator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Clip

/-! The exterior subtraction is stable under a local approximation in the eighth moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)

variable {X Y Z : Type} [Fintype X] [Fintype Y] {p : Law X} {q : Law Y}
    {U g h : X → Direction} {f : X → ℝ} {k j d : ℕ} {A B D E : ℝ}


theorem centered_difference {c : X → Z} {W : X → Direction}
    (hw : BoundedJet p k 8 A W)
    (hi : BoundedJet p k 4 B (fun x => (project univ p.mass c W x)⁻¹))
    (h₁ : BoundedJet p k 8 E (g-h)) (h₂ : BoundedJet p k 2 E (g-h)) :
    BoundedJet p k 2 (E+A*E*B)
      (fun x => centeredTest p c W g x - centeredTest p c W h x) := by
  have hr := conditional_gross (r := 2) c hw hi h₁
  have he : (fun x => centeredTest p c W g x - centeredTest p c W h x) =
      fun x => (g-h) x - conditional p.mass c W (g-h) x := by
    funext x
    have h₀ : conditional p.mass c W (g-h) x =
        conditional p.mass c W g x - conditional p.mass c W h x := conditional_sub p c W g h x
    rw [centeredTest,centeredTest,h₀,Pi.sub_apply]
    abel
  rw [he]
  exact h₂.minus hr (by decide)

open Reference
open Meet.Taylor (table)
open Recovery.Letter (Word)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior (Clip crop)

variable {Λ : Type} [Fintype Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
    {u : Letters Λ} (hu : ∀ S x, 0 < entries u S x)
    {n N r t : ℕ} {W T F : Word Λ N → Direction} {c : Word Λ N → Z}
    {H M : ℝ}

theorem centered_clip (hd : d ≤ k) (hr : 8 ≤ r) (ht : 0 < t)
    (hw : BoundedJet (table u hu (box N)) k 8 A W)
    (hi : BoundedJet (table u hu (box N)) k 4 B
      (fun x => (project univ (table u hu (box N)).mass c W x)⁻¹))
    (hT : BoundedJet (table u hu (box N)) k 2 H T)
    {hn : n ≤ N} (hc : Clip u k (max r t) M E hn F)
    (hl : ∀ G, BoundedJet (table u hu (box n)) k t (((k:ℝ)+1)*M) G →
      |coeff d (reading (table u hu (box N)) T
        (centeredTest (table u hu (box N)) c W (crop hn G)))| ≤ D) :
    |coeff d (reading (table u hu (box N)) T (centeredTest (table u hu (box N)) c W F))| ≤
      H*(((k:ℝ)+1)*E+A*(((k:ℝ)+1)*E)*B)+D := by
  obtain ⟨G,hG,hΔ⟩ := hc
  have hg := hl G ((hG.mono le_rfl (le_max_right ..) le_rfl).jet hu ht)
  have h₁ := (hΔ.mono le_rfl (by omega : 8 ≤ max r t) le_rfl).jet hu (by decide)
  have h₂ := (hΔ.mono le_rfl (by omega : 2 ≤ max r t) le_rfl).jet hu (by decide)
  have he := reading_difference hd hT (centered_difference hw hi h₁ h₂)
  exact (show ∀ a b : ℝ, |a| ≤ |a-b|+|b| from fun a b => by simpa only [sub_zero] using abs_sub_le a b 0) _ _ |>.trans (add_le_add he hg)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
