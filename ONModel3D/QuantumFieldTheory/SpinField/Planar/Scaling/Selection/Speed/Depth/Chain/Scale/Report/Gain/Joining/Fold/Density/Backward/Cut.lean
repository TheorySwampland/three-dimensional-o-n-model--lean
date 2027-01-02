module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Cut

/-! Summable successive posterior cutoffs can be tested by the complete signed row through degree zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward

open Reference Finset PowerSeries WordJet Actual
open Actual.Ancestor.Advance (tail_charge lift_coeff)
open Potential.Posterior (crop Envelope)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {s k r a M n : ℕ} {B D c ρ : ℝ}

theorem cut (hr : 0 < r) (hB : 0 ≤ B) (hD : 0 < D) (hc : 0 < c) (hρ : 2*c ≤ ρ)
    {T : ℕ → Reverse.Row A s} (ht : ∀ j ≤ k, Reverse.Cost q r a B (T j))
    (hn : n ≤ M) (hs : M ≤ s) (g : ∀ j, n ≤ j → Word A j → Direction)
    (hg : ∀ j, M ≤ j → j < s → ∀ h : n ≤ j,
      Potential.Posterior.Envelope q k r (D*exp (-(ρ*j)))
        (g (j+1) (Nat.le_succ_of_le h) - crop (Nat.le_succ j) (g j h))) :
    |coeff k (signed T (g s (hn.trans hs))) - coeff k (signed T (crop hs (g M hn)))| ≤
      ((k:ℝ)+1)*(D*(B*(2^a*Reverse.mass a c*exp (-(c*M))))) := by
  rw [signed_terms,signed_terms,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _
    (D*(B*(2^a*Reverse.mass a c*exp (-(c*M))))) ?_).trans_eq ?_
  rotate_left
  · simp only [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  intro j hj
  rw [lift_coeff]
  refine tail_charge (ht _ (Nat.sub_le k j)).bound hr hB hD hc hρ hn hs
    (fun i h x => coeff j (g i h x)) ?_
  intro i hi hi' h
  have h' := hg i hi hi' h j (mem_range_succ_iff.mp hj)
  simp only [Pi.sub_apply,map_sub] at h'
  exact h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward
end
