module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Continuous
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Split
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Path.Basic
import Mathlib.Tactic

/-! An internal mark test reads only the spin coordinates at the two
ends of its bonds. Expose the other bonds first, then use the restricted
spin pattern for the marks that remain. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag

open ExternalField.Decay (target)

variable {N : ℕ+} {Λ U : Finset Site} {B : Finset Bond} {β : ℝ}
    {t u : Site → ℝ} {a : Fin N} {σ : Pattern N Λ}

theorem weight_congr_prob (h : ∀ e ∈ B, prob β t e = prob β u e) (A : Finset Bond) :
    weight β B t A = weight β B u A := by
  refine Finset.prod_congr rfl fun e he => ?_
  rw [h e he]

theorem draw_congr_prob (h : ∀ e ∈ B, prob β t e = prob β u e) (F : Finset Bond → ℝ) :
    draw β B t F = draw β B u F :=
  Finset.sum_congr rfl fun A _ => congrArg (· * F A) (weight_congr_prob h A)

theorem prob_bonds_congr (h : ∀ x ∈ Λ, t x = u x) (β : ℝ) (e : Bond) (he : e ∈ bonds Λ) :
    prob β t e = prob β u e := by
  obtain ⟨hx,hy⟩ := mem_bonds.mp he
  rw [prob,prob,h _ hx,h _ hy]

theorem weight_bonds_congr (h : ∀ x ∈ Λ, t x = u x) (β : ℝ) (A : Finset Bond) :
    weight β (bonds Λ) t A = weight β (bonds Λ) u A :=
  weight_congr_prob (prob_bonds_congr h β) A

theorem draw_bonds_congr (h : ∀ x ∈ Λ, t x = u x) (β : ℝ) (F : Finset Bond → ℝ) :
    draw β (bonds Λ) t F = draw β (bonds Λ) u F :=
  draw_congr_prob (prob_bonds_congr h β) F

theorem draw_eq_test (h : ∀ x : ↥Λ, t x = (σ x).val a) (β : ℝ) (F : Finset Bond → ℝ) :
    draw β (bonds Λ) t F = test β a Λ F σ := by
  refine draw_bonds_congr (fun x hx => ?_) β F
  rw [axis_of_mem a σ hx]
  exact h ⟨x,hx⟩

theorem test_restrict (h : U ⊆ Λ) (β : ℝ) (a : Fin N) (F : Finset Bond → ℝ) (σ : Pattern N Λ) :
    test β a Λ (fun A => F (A ∩ bonds U)) σ =
      test β a U F (fun x => σ ⟨x.val,h x.property⟩) := by
  rw [test,draw_restrict (bonds_mono h)]
  exact draw_eq_test (fun x => axis_of_mem a σ (h x.property)) β F

theorem test_outer (h : U ⊆ Λ) (β : ℝ) (a : Fin N) (F : Finset Bond → ℝ) (σ : Pattern N Λ) :
    test β a Λ F σ = draw β (bonds Λ \ bonds U) (axis a σ) (fun D =>
      test β a U (fun A => F (A ∪ D)) (fun x => σ ⟨x.val,h x.property⟩)) := by
  rw [test,draw_outer (bonds_mono h)]
  exact draw_congr fun _ _ => draw_eq_test (fun x => axis_of_mem a σ (h x.property)) β _

theorem test_split (h : U ⊆ Λ) (β : ℝ) (a : Fin N) (F : Finset Bond → ℝ) (σ : Pattern N Λ) :
    test β a Λ F σ = test β a U (fun A =>
      draw β (bonds Λ \ bonds U) (axis a σ) (fun D => F (A ∪ D))) (fun x => σ ⟨x.val,h x.property⟩) := by
  rw [test,draw_split (bonds_mono h)]
  exact draw_eq_test (fun x => axis_of_mem a σ (h x.property)) β _

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag
