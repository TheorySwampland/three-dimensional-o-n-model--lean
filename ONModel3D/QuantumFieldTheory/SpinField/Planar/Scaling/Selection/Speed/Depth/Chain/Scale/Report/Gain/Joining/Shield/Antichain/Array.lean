module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Bands

/-! A single height of live rows is an array of independent
channels when all earlier coordinates have been specified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open UniqueCFT.Report (Law)

namespace Physical.TreeLaw

variable {I B Ω : Type} {S : Finset I} {w : I → B}

def plug (S : Finset I) (w : I → B) (x : ↥S → B) (i : I) :=
  if h : i ∈ S then x ⟨i,h⟩ else w i

theorem plug_inside (x : ↥S → B) (i : ↥S) : plug S w x i.val = x i :=
  dite_eq_left i.property

theorem plug_outside (x : ↥S → B) {i : I} (hi : i ∉ S) : plug S w x i = w i :=
  dite_eq_right hi

theorem plug_inj (S : Finset I) (w : I → B) : Function.Injective (plug S w) := by
  intro x y h
  exact funext fun i => (plug_inside x i (w := w)).symm.trans
    ((congrFun h i.val).trans (plug_inside y i))

variable [Fintype I] [Fintype B] (K : Ordered I (fun _ => B) Ω) (σ : Ω) (w : I → B)

theorem eval_array {j : ℕ} (hj : ∀ i ∈ S, K.level i = j) (f : (I → B) → ℝ) :
    K.eval σ w S f =
      (Law.array fun i : ↥S => K.kernel i.val σ w).mean (f ∘ plug S w) := by
  rw [Ordered.eval,← sum_subset (subset_univ (univ.image (plug S w))),
    sum_image (plug_inj S w).injOn]
  · refine sum_congr rfl fun x _ => congrArg (· * f (plug S w x)) ?_
    rw [← prod_subset (subset_univ S)]
    · rw [← prod_attach]
      change _ = ∏ i : ↥S, (K.kernel i.val σ w).mass (x i)
      refine prod_congr rfl fun i _ => ?_
      have he : K.kernel i.val σ (plug S w x) = K.kernel i.val σ w := by
        refine K.earlier _ _ _ _ (fun l hl => plug_outside _ ?_)
        intro hh
        rw [hj _ i.property,hj _ hh] at hl
        exact lt_irrefl _ hl
      simp only [Ordered.slot,i.property,ite_true,he,plug_inside]
    intro i _ hi
    simp only [Ordered.slot,hi,ite_false,plug_outside _ hi,ite_true]
  intro z _ hz
  obtain ⟨i,hi,he⟩ : ∃ i ∉ S, z i ≠ w i := by
    by_contra! he
    refine hz (mem_image.mpr ⟨S.restrict z,mem_univ _,funext fun i => ?_⟩)
    by_cases hi : i ∈ S
    · exact dite_eq_left hi
    exact (plug_outside _ hi).trans (he _ hi).symm
  rw [prod_eq_zero (mem_univ i),zero_mul]
  simp only [Ordered.slot,hi,he,ite_false]

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
