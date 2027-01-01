module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After scalar reparametrization the degree read by the row is
the number of slots. Each ordered choice of input powers gives one
block composition of the same total degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate

open Finset PowerSeries WordJet
open FormalMultilinearSeries (compPartialSumTarget compPartialSumSource mem_compPartialSumTarget_iff
  mem_compPartialSumSource_iff compChangeOfVariables_sum compChangeOfVariables_length
  compChangeOfVariables_blocksFun)
open Marginal
open scoped Classical

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k j : ℕ}

abbrev Choice := Σ j : ℕ, Fin j → ℕ

def entry (F : FormalMultilinearSeries ℝ X E) (R : FormalMultilinearSeries ℝ X X)
    (f : E →L[ℝ] ℝ) (x : X) (j : ℕ) (t : ℝ) (u : Choice) :=
  f (F u.1 (fun i => R (u.2 i) (fun _ => x))) *
    (if j = u.1 then t^(∑ i, u.2 i) else 0)

theorem slots (k : ℕ) (F : FormalMultilinearSeries ℝ X E) (R : FormalMultilinearSeries ℝ X X)
    (f : E →L[ℝ] ℝ) (x : X) (j : ℕ) (t : ℝ) :
    coeff j ((collect k F R f x).2 t) =
      ∑ u ∈ compPartialSumSource 1 (k+1) (k+1), entry F R f x j t u := by
  simp only [collect,Prod.snd_sum,Prod.smul_snd,Grade.basis,Grade.mono,
    Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,smul_eq_mul,coeff_C_mul_X_pow]
  symm
  unfold indices
  apply compChangeOfVariables_sum
  rintro ⟨m,r⟩ hr
  unfold entry
  congr 1
  · apply congrArg f
    rw [FormalMultilinearSeries.compAlongComposition_apply]
    apply F.congr (compChangeOfVariables_length 1 (k+1) (k+1) hr).symm
    intros
    rw [← compChangeOfVariables_blocksFun 1 (k+1) (k+1) hr,
      FormalMultilinearSeries.applyComposition,Function.comp_def]
  rw [compChangeOfVariables_length]
  rfl

theorem curve_eq (k : ℕ) (R : FormalMultilinearSeries ℝ X X) (x : X) (t : ℝ) :
    curve k R x t = ∑ i ∈ Ico 1 (k+1), t^i • R i (fun _ => x) := by
  rw [curve,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by rw [Nat.add_comm 1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate
end
