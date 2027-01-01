module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Slide.Law


/-! A restriction to shifted coordinates preserves a centered shield when the retained positions are fixed throughout the shield. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Slide

open Finset UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update
open Actual.Update.Ring
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A X U Z : Type} {m N n s l r a d k : ℕ} {u v : Site}
    {h : τ u (box s) ⊆ box N} {hs : s ≤ N}
    {b : X → Z} {P : Precision}
    {H : Layers A} {R : Finset (Fin (d+1))}

variable {e : Equiv.Perm ↥(box N)}

theorem shield_pull [Fintype X] {p : Law (Word X l)} {q : Law (Word X N)}
    {ι : ↥(box N) → ↥(box l)} {ε : ℝ}
    (hi : Function.Injective ι) (hn : box n ⊆ box N) (hn' : box n ⊆ box l)
    (hm : m ≤ n) (he : ∀ i : ↥(box N), i.val ∈ box n → (ι i).val = i.val)
    (hu : Image p q (fun x => x ∘ ι)) (hp : Shield p b m hn' ε) :
    Shield q b m hn ε := by
  intro F hF hR
  have ht : ReadsOn (fun i : ↥(box l) => i.val ∈ box m) (fun x => F (x ∘ ι)) := by
    intro x y hx
    exact hR _ _ fun i h => hx (ι i) (by change (ι i).val ∈ box m;rw [he i (box_subset hm h)];exact h)
  obtain ⟨g,hg⟩ := hp _ (fun _ => hF _) ht
  refine ⟨g,fun H hH hE => ?_⟩
  have h₁ : Exterior b n (fun x : Word X l => H (x ∘ ι)) := by
    intro x y hxy hx
    refine hE _ _ (funext fun i => congrFun hxy (ι i)) fun i hi' => hx (ι i) ?_
    intro ht
    have hni : (ι i).val ∈ box n := box_subset (Nat.sub_le n 4) ht
    let j : ↥(box N) := ⟨(ι i).val,hn hni⟩
    have hij : i = j := hi (Subtype.ext (he j hni).symm)
    exact hi' (hij.symm ▸ (show j.val ∈ Recovery.Layer.Band.domain n from ht))
  have h₂ (x : Word X l) : innerOutput b hn (x ∘ ι) = innerOutput b hn' x :=
    funext fun i => congrArg b (congrArg x (Subtype.ext (he ⟨i.val,hn i.property⟩ i.property)))
  rw [← hu.mean]
  simp only [h₂]
  exact hg _ (fun _ => hH _) h₁

set_option maxHeartbeats 600000 in
theorem Fits.shield [Fintype X] {p : Law (Word X l)} {q : Law (Word X N)}
    {ε : ℝ} (he : Fits u s e) (hh : τ (-u) (box N) ⊆ box l)
    (hn : box n ⊆ box N) (hn' : box n ⊆ box l)
    (hm : m ≤ n) (hs : n ≤ s) (hu : Image p q (crop hh)) (hp : Shield p b m hn' ε) :
    Shield (image q e) b m hn ε := by
  have hpush : Image p (image q e) (fun x => x ∘ (atSite hh ∘ e)) := by
    have h₀ := hu.comp (image_turn q e)
    exact h₀
  refine shield_pull (ι := atSite hh ∘ e) ((atSite_inj hh).comp e.injective) hn hn' hm
    (fun i hi => ?_) hpush hp
  change -u+(e i).val = i.val
  rw [he i (box_subset hs hi),neg_add_cancel_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Slide
end
