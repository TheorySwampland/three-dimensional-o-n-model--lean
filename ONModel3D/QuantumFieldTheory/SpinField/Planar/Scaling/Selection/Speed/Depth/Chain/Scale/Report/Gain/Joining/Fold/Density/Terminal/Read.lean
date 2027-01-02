module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Envelope
import Mathlib.Tactic.Positivity

/-! Compare the same signed and unsigned finite rows against a covariance. Both rows use the identical crop of the smaller test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal

open Filter Finset Reference MeasureTheory NonGaussian
open Actual
open Actual.Jet (Fields Laws Solvers)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Green (discount discount_pos discount_one)
open Fold.Potential.Posterior (crop)
open Word.Arm (Sampling)
open WordJet (Direction)
open PowerSeries (coeff)
open Real (exp)
open Actual.Ancestor.Advance (panel_read weighted weighted_terms read_envelope)
open Backward (signed signed_terms signed_read)
open Reverse (Cost normAt)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {N m n k H i s t j r a : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y W : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {x : X} {B D E : ℝ}

def defect (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (F T : Laws A X S)
    (s : ℕ) (x : X) (i : ℕ) {n H : ℕ} (hn : n ≤ H) (hH : H ≤ S s)
    (g : Word A n → Direction) (V : Word A H → Direction) :=
  signed_read T s x i (hn.trans hH) g -
    (panel_read hκ hq F s x i hH (V * crop hn g) -
      panel_read hκ hq F s x i (hn.trans hH) g * panel_read hκ hq F s x i hH V)

theorem signed_envelope {p : Letters A} (hB : 0 ≤ B)
    {U : ℕ → Reverse.Row A H} (hu : ∀ j ≤ k, Cost p r a B (U j))
    (hn : n ≤ H) {g : Word A n → Direction}
    (hg : Fold.Potential.Posterior.Envelope p k r D g) :
    |coeff k (signed U (crop hn g))| ≤ ((k:ℝ)+1)*(B*(1+n)^a*D) := by
  rw [signed_terms]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (B*(1+n)^a*D) ?_).trans_eq ?_
  · intro j hj
    exact ((hu _ (Nat.sub_le k j)).bound n hn (fun x => coeff j (g x))).trans
      (mul_le_mul_of_nonneg_left (hg j (mem_range_succ_iff.mp hj)) (by positivity))
  simp only [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal
end
