module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave.Count

/-! An upper bound on the periodic chemical pressure. The two
correction terms are both proportional to the density of turning
planes and independent of the size of the ambient cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave

open StatisticalMechanics Susceptibility NonGaussian Threshold PhaseDiagram.XY
open PhaseDiagram.Threshold (Cube Side project)
open FixedCenter.Large (uniform)
open Stiffness.Slab (kernel kernel_nonneg kernel_shift)

def density (L : Side) (t : ℝ) : ℝ :=
  Real.log (Imaginary.total (network L).charge (network L).coupling
    (fun e => t * uniform e) 1 /
      PhaseDiagram.XY.partition (network L).charge (network L).coupling 1) /
    Fintype.card (Cube L)

def energy (q : ℕ) (h : ℝ) : ℝ :=
  h ^ 2 + (2 * h + 6 * betaChi) * (6 * betaChi) / q

variable {L : Side} {q : ℕ} [NeZero q] (hd : 2*q ∣ L.val)

theorem energy_bound {h : ℝ} (hh : 0 < h) :
    (∑ x, (h + Fold.field (network L) (state hd) x) ^ 2) ≤
      Fintype.card (Cube L) * energy q h := by
  let w := Fold.field (network L) (state hd)
  have hβ := betaChi_pos
  have hc : 0 ≤ 2 * h + 6 * betaChi := by positivity
  have h₁ : ∀ x, (h + w x) ^ 2 ≤ h ^ 2 + (2*h + 6 * betaChi) * w x := by
    intro x
    have ha : 0 ≤ w x := Fold.field_nonneg _ _ _
    have hb : w x ≤ 6 * betaChi := field_le _ _
    linarith only [mul_le_mul_of_nonneg_right hb ha]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun x _ => h₁ x)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Fold.field_sum_le _ _).trans (loss_le hd)) hc)).trans_eq ?_
  unfold energy
  ring

include hd in
theorem periodic_bound {h : ℝ} (hh : 0 < h) (μ : ℝ) :
    density L (speed q μ) ≤ 12 * betaChi / q + energy q h / 2 * row q h μ L := by
  let G := network L
  let w := fun x => h + Fold.field G (state hd) x
  have hn (x) : 0 ≤ w x := add_nonneg hh.le (Fold.field_nonneg _ _ _)
  have hp : 0 < (Fintype.card (Cube L) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h₁ := Fold.screen (compatible hd μ) (distinct L) (w := fun _ => h) (fun _ => hh.le)
  rw [gauge_eq,Imaginary.total_gradient _ _ _ _ (0 : Cube L)] at h₁
  rw [density,div_le_iff₀ hp]
  refine h₁.trans (le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (loss_le hd) zero_le_two)
    (div_le_div_of_nonneg_right (le_trans ?_ ((convolution_le q h μ w).trans
      (mul_le_mul_of_nonneg_right (energy_bound hd hh) (row_nonneg q h μ L)))) zero_le_two)) ?_)
  · refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    change w x * w y * kernel (N := 2) 0 1 Prod.fst (FixedCenter.Large.target (project L))
        (fun _ => betaChi) (fun _ => h) x y *
      (Real.cosh (phase hd μ x - phase hd μ y) - 1) ≤ _
    rw [contact,mul_comm (weight _ _ _),← mul_assoc,← kernel_shift (project L) x y]
    exact mul_le_mul_of_nonneg_left (phase_cost hd μ x y)
      (mul_nonneg (mul_nonneg (hn x) (hn y)) (kernel_nonneg Ray.axes (fun _ => betaChi_pos.le) _ _))
  · exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave
end
