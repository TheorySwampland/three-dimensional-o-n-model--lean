module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Charge
public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Price

/-! The six excess costs are continuous decreasing functions of the
remaining amplitudes. Thus their sum admits a single transverse test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion

open MeasureTheory

variable {I : Type} [AddCommGroup I]

def loss (β t : ℝ) (n d : ℕ) (p : Site →+ I) (i : I) (δ C : ℝ) (a : I → ℝ) :=
  ∑ k : Fin 3, (excess β t n d k p i (δ*d) a + excess β t n 1 k p i C a)

theorem continuous_loss (β t : ℝ) (n d : ℕ) (p : Site →+ I) (i : I) (δ C : ℝ) :
    Continuous (loss β t n d p i δ C) :=
  continuous_finsetSum _ fun _ _ =>
    (continuous_excess ..).add (continuous_excess ..)

theorem loss_nonneg (β t : ℝ) (n d : ℕ) (p : Site →+ I) (i : I) (δ C : ℝ) (a : I → ℝ) :
    0 ≤ loss β t n d p i δ C a :=
  Finset.sum_nonneg fun _ _ => add_nonneg (le_max_right ..) (le_max_right ..)

theorem loss_anti {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) (n d : ℕ) (p : Site →+ I) (i : I) (δ C : ℝ) :
    AntitoneOn (loss β t n d p i δ C) (Set.Icc 0 1) := by
  intro a ha b hb hab
  refine Finset.sum_le_sum fun k _ => ?_
  exact add_le_add (excess_anti hβ _ _ _ _ _ _ _ ha hb hab)
    (excess_anti hβ _ _ _ _ _ _ _ ha hb hab)

variable [Fintype I] {N : ℕ+} {b : Fin N} {β t h δ C W : ℝ} {d n : ℕ} {p : Site →+ I} {i : I}

theorem integral_loss (hx : ∀ k : Fin 3,
    (∫ σ, excess β t n d k p i (δ*d) (fun x => |(σ x).val b|) ∂Ghost.law N β p h) ≤ W ∧
    (∫ σ, excess β t n 1 k p i C (fun x => |(σ x).val b|) ∂Ghost.law N β p h) ≤ W) :
    (∫ σ, loss β t n d p i δ C (fun x => |(σ x).val b|) ∂Ghost.law N β p h) ≤ 6 * W := by
  have hi (k : Fin 3) (m : ℕ) (w : ℝ) :
      Integrable (fun σ => excess β t n m k p i w (fun x => |(σ x).val b|)) (Ghost.law N β p h) :=
    ((continuous_excess ..).comp (continuous_coord b)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  unfold loss
  rw [integral_finsetSum]
  case hf => exact fun k _ => (hi k d (δ*d)).add (hi k 1 C)
  refine (Finset.sum_le_sum (g := fun _ => W+W) fun k _ => ?_).trans_eq (by simp; ring)
  rw [integral_add (hi k d (δ*d)) (hi k 1 C)]
  exact add_le_add (hx k).1 (hx k).2

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion
end
