module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Law
public import UniqueCFT.Conformal.Kelvin.Test

/-!
# Similarity and inversion of all coordinates of a record

Each transformed test is uniquely determined by its pointwise
formula. Apply conformal covariance on a finite list to identify
the joint law of the individually chosen transforms.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball

open Critical Critical.Interaction Stress MeasureTheory QFTInfra.Foundation
open UniqueCFT.Kelvin (inv inv_inv)

variable {I : Type} {μ : FieldLaw 2} {f : I → SpinTest 2} {k Δ : ℝ}

def shift (k : ℝ) (b x : Point 2) := k • x + b

theorem shift_onto (hk : 0 < k) (b : Point 2) : Function.Surjective (shift k b) :=
  fun y => ⟨k⁻¹ • (y - b),by rw [shift,smul_inv_smul₀ hk.ne',sub_add_cancel]⟩

theorem similarity (h : ConformalLaw μ Δ) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hk : 0 < k) (b : Point 2) :
    ∃ g : I → SpinTest 2, μ.toMeasure.map (values f) = μ.toMeasure.map (values g) ∧
      ∀ i, tsupport ⇑(g i) ⊆ shift k b '' tsupport ⇑(f i) := by
  have hu (n : ℕ) (d : Fin n → I) :
      ∃ G : Fin n → SpinTest 2, SameLaw μ (f ∘ d) G ∧
        ∀ i x, G i (shift k b x) = k ^ (Δ - 3) • f (d i) x := by
    simpa only [Matrix.one_mulVec,shift,Function.comp_apply] using
      (h n (f ∘ d) (fun i => hf (d i))).1 1 b k (by simp) hk
  choose G _ hG using fun i => hu 1 (fun _ => i)
  let g (i : I) := G i 0
  refine ⟨g,same_record ?_,?_⟩
  · intro n d
    obtain ⟨H,hh,hH⟩ := hu n d
    have he : H = g ∘ d := by
      funext i
      apply SchwartzMap.ext
      intro y
      obtain ⟨x,rfl⟩ := shift_onto hk b y
      exact (hH i x).trans (hG (d i) 0 x).symm
    exact he ▸ hh
  intro i
  have hc : Continuous (shift k b) := by unfold shift; fun_prop
  refine closure_minimal ?_ (((hf i).isCompact.image hc).isClosed)
  intro y hy
  obtain ⟨x,rfl⟩ := shift_onto hk b y
  refine ⟨x,subset_tsupport _ ?_,rfl⟩
  intro hx
  exact hy ((hG i 0 x).trans (by rw [hx,smul_zero]))

theorem inversion (h : ConformalLaw μ Δ) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (h₀ : ∀ i, 0 ∉ tsupport ⇑(f i)) :
    ∃ g : I → SpinTest 2, μ.toMeasure.map (values f) = μ.toMeasure.map (values g) ∧
      ∀ i, Function.support ⇑(g i) ⊆ inv '' tsupport ⇑(f i) := by
  have hu (n : ℕ) (d : Fin n → I) := (h n (f ∘ d) (fun i => hf (d i))).2
    (fun i => h₀ (d i))
  choose G _ hG using fun i => hu 1 (fun _ => i)
  let g (i : I) := G i 0
  refine ⟨g,same_record ?_,?_⟩
  · intro n d
    obtain ⟨H,hh,hH⟩ := hu n d
    have he : H = g ∘ d := by
      funext i
      apply SchwartzMap.ext
      intro y
      by_cases hy : y = 0
      · subst y
        exact (hH i).1.trans (hG (d i) 0).1.symm
      exact ((hH i).2 y hy).trans ((hG (d i) 0).2 y hy).symm
    exact he ▸ hh
  intro i y hy
  have hy' : y ≠ 0 := by
    rintro rfl
    exact hy (hG i 0).1
  refine ⟨inv y,subset_tsupport _ ?_,inv_inv y⟩
  intro hx
  exact hy (((hG i 0).2 y hy').trans (by
    change _ • f i (inv y) = 0
    rw [hx,smul_zero]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball
end
