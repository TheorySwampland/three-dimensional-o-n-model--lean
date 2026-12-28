module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

/-! An estimate on the two real endpoint histories gives a uniform
coefficient estimate. Adjoining the test direction to the index keeps
the truncation threshold independent of the direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}

def direction (z : ι × X) : X := NormedSpace.normalize z.2

theorem Translates.of_normalized
    (h : ∀ k R : ℕ, ∀ᶠ m in atTop,
      (fun z : ι × X => term (q ∘ Prod.fst) k direction z -
        term (rebase p x m ∘ Prod.fst) k direction z)
        =O[l ×ˢ ⊤] fun z => a z.1 ^ R) :
    Translates l a x p q := by
  intro k R
  filter_upwards [h k R] with m hm
  have hs := (isBigO_refl (fun z : ι × X => ‖z.2‖ ^ k) _).smul hm
  refine hs.congr (fun z => ?_) (fun z => ?_)
  · have he (L : X [×k]→L[ℝ] E) :
        ‖z.2‖ ^ k • L (fun _ => direction z) = L (fun _ => z.2) := by
      simpa only [prod_const, card_univ, Fintype.card_fin, direction,
        NormedSpace.norm_smul_normalize] using
          (L.map_smul_univ (fun _ => ‖z.2‖) (fun _ => direction z)).symm
    simp only [term, Function.comp_apply, smul_sub, he]
  · exact mul_comm _ _

open WordJet PowerSeries Meet.Sparse

variable {u v : Family ι X ℝ}

/-- A fixed common depth may be picked separately for each target
degree. Its two endpoints and test direction are compared on a single
history before taking any Taylor coefficient. -/
theorem of_joint (ha : PositiveScale l a)
    (h : ∀ k : ℕ, ∃ (H : ι × X → History) (z : ∀ i, Thread.Path (H i))
        (V : ι × X → Change) (B D : ℕ) (L U c : ℝ) (F : ι × X → ℝ),
      Change.Joint (l ×ˢ ⊤) (a ∘ Prod.fst) H z V k B D L U c F ∧
      (∀ j, ∀ᶠ i in l ×ˢ (⊤ : Filter X), coeff j (V i).atSource =
        coeff j (along (u i.1) (x i.1) (direction i))) ∧
      (∀ᶠ i in l ×ˢ (⊤ : Filter X), coeff k (V i).atTarget =
        term (v ∘ Prod.fst) k direction i)) :
    Translates l a x u v := by
  refine Translates.of_normalized fun k R => ?_
  obtain ⟨H,z,V,B,D,L,U,c,F,hv,h₁,h₂⟩ := h k
  have hp : PositiveScale (l ×ˢ (⊤ : Filter X)) (a ∘ Prod.fst) :=
    ⟨tendsto_fst.eventually ha.pos, ha.zero.comp tendsto_fst⟩
  exact hv.directional hp (u ∘ Prod.fst) (v ∘ Prod.fst) (x ∘ Prod.fst) direction h₁ h₂ R

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
