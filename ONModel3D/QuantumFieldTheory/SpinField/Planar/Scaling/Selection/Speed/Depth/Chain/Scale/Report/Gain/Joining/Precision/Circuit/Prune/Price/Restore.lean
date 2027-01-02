module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Price.Keep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Restore the physical measure after applying the two second moment estimates. Only the exterior part of the total volume remains outside the product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Network Network.Diagram Real
open Depth.Radial.Magnetic.Word.Restore.Product (branchRate branchRate_pos branchRate_gap)
open Network.Flow (gapRate gapRate_pos markPrice markPrice_pos)
open Shield.Raw.Gate (discount)
open UniqueCFT.Report (Law)
open scoped Classical ENNReal

variable {Ω ι I Z : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype Z]
    {μ : Measure Ω} {P : Layout Volume.Space Ω} {A B L C K η E : ℝ}
    {S : Finset ι} {w : ι → Flow.Family} {D : ι → ℝ}
    {X : ∀ i, Branch (Flow.form (Flow.kinds (w i))) → Ω → ℝ}

open Finset

def forestDiscount (η B E : ℝ) (S : Finset ι) (w : ι → Flow.Family) (D : ι → ℝ) :=
  branchRate η B * (E + ∑ i ∈ S, Flow.gaps (w i).2 (D i))

theorem restore_entry {a₀ : ℝ} (ha : 0 < a₀) (h : Control A B L C K (chainRate η B / a₀) (η/2*gapRate B))
    (hη : 0 < η) {d : ℝ} (hd : forestDiscount η B E S w D = d)
    (hl : Second (discount μ d) P.leg) (hg : Second (discount μ d) P.gap)
    (hr : ∀ i ∈ S, Registered A B L (D i) (w i))
    (hs : (S : Set ι).PairwiseDisjoint (fun i => region A B L (picture (w i)) none))
    (ht : ∀ i ∈ S, Tree P (discount μ d) A B L C K (chainRate η B / a₀)
      (η/2*gapRate B) (picture (w i)) (absolute (X i)))
    (hi : Integrable (∏ i ∈ S, reading A B (picture (w i)) (absolute (X i)) none) μ)
    (Q : Ω → I → Law Z) (J : Finset I) (z : I → Z) {g : (I → Z) → ℝ}
    (hf : ∀ v, |g v| ≤ 1) :
    a₀^(∑ i ∈ S, Flow.count (w i).2) * |entry μ A B S w X Q J z g| ≤ exp (branchRate η B * E) *
      ∏ i ∈ S, scaleWeight C (markPrice B) η (η*gapRate B) (D i) (w i) := by
  have hC := zero_le_one.trans h.one
  have hB : 0 < B := (sq_nonneg A).trans_lt h.ratio
  have hu := entry_le (X := X) h (le_refl (0:ℝ)) hl hg hr hs ht
    (hi.smul_measure ENNReal.ofReal_ne_top) Q J z hf
  have he : entry (discount μ d) A B S w X Q J z g =
      exp (-d)*entry μ A B S w X Q J z g := by
    rw [entry,entry,discount,integral_smul_measure,ENNReal.toReal_ofReal (exp_pos _).le,
      smul_eq_mul]
  rw [he,abs_mul,abs_of_pos (exp_pos _),exp_neg,inv_mul_le_iff₀ (exp_pos d)] at hu
  refine (mul_le_mul_of_nonneg_left hu (pow_pos ha _).le).trans ?_
  have hs₁ (i : ι) :
      a₀^Flow.count (w i).2 *
        scaleWeight C (chainRate η B / a₀) 0 (η/2*gapRate B) (D i) (w i) =
      scaleWeight C (chainRate η B) 0 (η/2*gapRate B) (D i) (w i) := by
    rw [scaleWeight,scaleWeight,div_pow]
    field_simp
  rw [mul_left_comm,← Finset.prod_pow_eq_pow_sum,← prod_mul_distrib]
  simp only [hs₁]
  rw [← hd,forestDiscount,mul_add,exp_add,Finset.mul_sum,Real.exp_sum,mul_assoc,
    ← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => ?_)
    (fun i _ => reserve_slot hC hB hη _ _)) (exp_pos _).le
  exact mul_nonneg (exp_pos _).le (mul_nonneg
    (mul_nonneg (pow_nonneg hC _) (pow_nonneg (chainRate_pos η hB).le _)) (exp_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
