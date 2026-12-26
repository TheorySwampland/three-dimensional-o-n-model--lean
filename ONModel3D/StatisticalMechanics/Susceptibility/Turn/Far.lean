module

public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Weight
public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Hat

/-! The far part of a plane current correlation is nonnegative. A spatial
gradient can be read on the edges in direction zero alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn

open PhaseDiagram.Threshold (Side Cube project project_step)
open Susceptibility.Torus (frame Edge)
open Window (gradient W W_le_one)

variable {N : ℕ+} {D : ℝ} {L : Side} {n : ℕ}
  (A : Frame N (Cube L) (Edge L) D) (f : Cube L → ℝ)
  (p q : Fin N) (φ : ZMod L.val → ℝ)

/-- Current product outside the time window. -/
def far (n : ℕ) : ℝ :=
  ∑ x : Cube L, ∑ y : Cube L, (1 - W n (y 2 - x 2)) *
    (gradient φ (x,0) * gradient φ (y,0) * corr A f p q (x,0) (y,0))

theorem gradient_first (x : Cube L) : gradient φ (x,0) = φ (x 0 + 1) - φ (x 0) := by
  simp [Window.gradient, FixedCenter.Large.target, project_step]

theorem gradient_other (x : Cube L) (i : Fin 3) (hi : i ≠ 0) : gradient φ (x,i) = 0 := by
  simp [Window.gradient, FixedCenter.Large.target, project_step, hi.symm]

theorem sum_edge {F : Edge L → ℝ} (hF : ∀ x i, i ≠ 0 → F (x,i) = 0) :
    ∑ e, F e = ∑ x, F (x,0) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) fun i _ hi => hF x i hi

theorem far_eq (n : ℕ) : far A f p q φ n =
    ∑ e : Edge L, ∑ d : Edge L, (1 - W n (d.1 2 - e.1 2)) *
      (gradient φ e * gradient φ d * corr A f p q e d) := by
  symm
  refine Eq.trans (sum_edge ?_) (Finset.sum_congr rfl fun x _ => sum_edge ?_)
  · intro x i hi
    simp only [gradient_other φ x i hi, zero_mul, mul_zero, Finset.sum_const_zero]
  · intro y i hi
    simp only [gradient_other φ y i hi, zero_mul, mul_zero]

theorem far_nonneg (G : Torus.Data N D) (g : ZMod L.val → ℝ) (hn : 0 < n) :
    0 ≤ far (frame G L) (fun x => g (x 0)) p q φ n := by
  simp only [far, gradient_first]
  exact weighted_nonneg G g p q (fun z _ => φ (z+1) - φ z)
    (ρ := fun t => 1 - W n t) fun t => sub_nonneg.mpr (W_le_one hn t)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn
end
