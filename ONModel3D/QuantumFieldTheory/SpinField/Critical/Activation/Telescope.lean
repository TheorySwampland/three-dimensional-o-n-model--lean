module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Products

/-! Double telescoping from os/vector/activate.md (2).
Work with the change in a whole window reading when another
window is inserted. Both windows may use the same sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Charge
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

variable {T : Type} [AddCommGroup T] [Fintype T] {k : ℕ}
  {g : Weight T i j} {β : ℝ} {q : Site →+ T}

theorem double_telescope {ι : Type} [DecidableEq ι] [Fintype ι]
    (F : Finset ι → Finset ι → ℝ) (C : ι → ι → ℝ)
    (h : ∀ A B : Finset ι, ∀ x ∉ A, ∀ y ∉ B,
      |F (insert x A) (insert y B) - F A (insert y B) -
        (F (insert x A) B - F A B)| ≤ C x y) :
    |F Finset.univ Finset.univ - F ∅ Finset.univ - (F Finset.univ ∅ - F ∅ ∅)| ≤
      ∑ x, ∑ y, C x y := by
  have he := telescope Finset.univ (fun A => F A Finset.univ - F A ∅)
    (fun x => ∑ y, C x y) (by
      intro A _ x _ hx
      have hh := telescope Finset.univ (fun B => F (insert x A) B - F A B) (C x)
        (fun B _ y _ hy => h A B x hx y hy)
      refine le_trans ?_ hh
      exact le_of_eq (congrArg abs (by ring)))
  refine le_trans ?_ he
  exact le_of_eq (congrArg abs (by ring))

def kernelRatio (k : ℕ) : ℝ := large k^2 / small k^2

def insertionRate (k : ℕ) : ℝ := large k * kernelRatio k

theorem insertionRate_nonneg (k : ℕ) : 0 ≤ insertionRate k :=
  mul_nonneg (large_pos _).le (div_nonneg (sq_nonneg _) (sq_nonneg _))

theorem CovarianceBound.log_pair_partial (hc : CovarianceBound β q i j)
    (hp : PositivePairs β q i j) (hg : IsChargeWeight i j g)
    (p r : Fin k → Leg T i j) (A B : Finset (Fin k)) (x : Fin k) (hx : x ∉ A)
    (y : Fin k) (hy : y ∉ B) :
    let F := fun U V => logZ β q (g * partialWeight r V * partialWeight p U)
    |F (insert x A) (insert y B) - F A (insert y B) -
      (F (insert x A) B - F A B)| ≤ kernelRatio k * kernel β q g (p x).pos (r y).pos := by
  let f := partialWeight r B * partialWeight p A
  have hf : IsChargeWeight i j f := admissible_mul (admissible_partial _ _) (admissible_partial _ _)
  have h := (hc.logZ_pair (admissible_mul hg hf) (p x) (r y)).trans
    (hp.reweight hg hf (sq_pos_of_pos (small_pos k)) (projected_double r p B A) _ _)
  dsimp only
  rw [partialWeight_insert _ hx,partialWeight_insert _ hy]
  dsimp only [f] at h
  simp only [mul_left_comm,mul_comm] at h ⊢
  exact h

theorem CovarianceBound.log_window (hc : CovarianceBound β q i j)
    (hp : PositivePairs β q i j) (hg : IsChargeWeight i j g)
    (p r : Fin k → Leg T i j) :
    |Real.log (avg β q (g * fullWeight r) (multiplier (fullWeight p))) -
      Real.log (avg β q g (multiplier (fullWeight p)))| ≤
      kernelRatio k * ∑ x, ∑ y, kernel β q g (p x).pos (r y).pos := by
  have ht := double_telescope
    (fun U V => logZ β q (g * partialWeight r V * partialWeight p U))
    (fun x y => kernelRatio k * kernel β q g (p x).pos (r y).pos)
    (hc.log_pair_partial hp hg p r)
  simp only [partialWeight_empty,mul_one,← Finset.mul_sum] at ht
  rw [← logZ_step _ _ (admissible_mul hg (admissible_full r)) (admissible_full p),
    ← logZ_step _ _ hg (admissible_full p)]
  exact ht

theorem CovarianceBound.insert_window (hc : CovarianceBound β q i j)
    (hp : PositivePairs β q i j) (hg : IsChargeWeight i j g)
    (p r : Fin k → Leg T i j) :
    |avg β q (g * fullWeight r) (multiplier (fullWeight p)) -
      avg β q g (multiplier (fullWeight p))| ≤
      insertionRate k * ∑ x, ∑ y, kernel β q g (p x).pos (r y).pos := by
  have ha := avg_full_bounds β q (admissible_mul hg (admissible_full r)) p
  have hb := avg_full_bounds β q hg p
  rw [insertionRate,mul_assoc]
  exact abs_sub_le_of_log_bound ((small_pos k).trans_le ha.1) ((small_pos k).trans_le hb.1)
    ha.2 hb.2 (hc.log_window hp hg p r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
