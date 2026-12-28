module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Moment

/-! # Agreement of commuting mirrors below residual degree three halves

For a difference of the actions of two commuting involutions, the two
reflected coefficients have opposite signs. Their even parts are again
positive reflection kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace Primary

variable {W : Type} [AddCommGroup W] [Module ℝ W] {m : ℕ} {q : ℝ}
    (p : Primary m q W) {a : Space}

/-- Even part of the residual coefficient, without a factor of one half. -/
def symm (a : Space) (A : W) (x : Space) := p.entry a A x + p.entry a A (-x)

theorem symm_parity (a : Space) (A : W) : Parity 0 (p.symm a A) := by
  intro t x
  simp [symm, add_comm]

theorem symm_slice (hm : (-1:ℝ)^m = 1) (ha : Normal a) (A : W) :
    Slice q a (p.symm a A) := by
  have he : p.symm a A = p.entry a A + p.entry a (p.C a A) := by
    funext x
    rw [symm, Pi.add_apply, p.entry_swap ha, hm, one_mul]
  rw [he]
  exact (p.entry_slice ha A).add (p.entry_slice ha _)

theorem symm_pos (hm : (-1:ℝ)^m = 1) (i : Fin 3) {A : W} (hA : A ≠ 0) :
    0 < p.symm (basis i) A (basis i) := by
  have hc : p.C (basis i) A ≠ 0 := by
    intro hz
    have h₁ := p.C_squared (.coord i) A
    rw [hz, map_zero, hm, one_smul] at h₁
    exact hA h₁.symm
  have hp := p.entry_pos hc i
  rw [p.entry_swap (.coord i), hm, one_mul] at hp
  exact add_pos (p.entry_pos hA i) hp

theorem opposite_zero (hm : (-1:ℝ)^m = 1) (hq : q < 3/2) (i : Fin 3)
    (ha : Normal a) {A : W} (hop : p.C (basis i) A = -p.C a A) : A = 0 := by
  by_contra hA
  have hn : 2*q < 3 + (↑(0:ℕ) : ℝ) := by norm_num; linarith
  have hs := (p.symm_slice hm (.coord i) A).moment_pos (p.symm_pos hm i hA)
    hn (p.symm_parity _ _)
  obtain ⟨R,hR,hr⟩ := (hs.and (eventually_gt_atTop (0:ℝ))).exists
  have hh := (p.symm_slice hm ha A).moment_nonneg (sq_pos_of_pos hr)
    hn (p.symm_parity _ _)
  have he : moment (R^2) 0 (basis i) (p.symm (basis i) A) =
      -moment (R^2) 0 a (p.symm a A) := by
    unfold moment
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [symm, entry, hop, map_neg, pow_zero]
    ring
  linarith

theorem equal_of_commute (hm : (-1:ℝ)^m = 1) (hq : q < 3/2) (i : Fin 3)
    (ha : Normal a) (hc : ∀ A, p.C (basis i) (p.C a A) = p.C a (p.C (basis i) A)) :
    p.C (basis i) = p.C a := by
  ext A
  apply sub_eq_zero.mp
  apply p.opposite_zero hm hq i ha
  rw [map_sub, map_sub, p.C_squared (.coord i), p.C_squared ha, hc, neg_sub]

end Primary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
