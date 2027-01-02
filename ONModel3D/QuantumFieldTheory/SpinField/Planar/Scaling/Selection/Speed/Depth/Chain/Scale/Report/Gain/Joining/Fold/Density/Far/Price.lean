module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Far.Jet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Account for every interpolation node at every retained jet order with a single finite constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far

open Finset Reference PowerSeries WordJet Filter MeasureTheory NonGaussian
open Actual Actual.Update
open Actual.Ancestor.Marginal (energySeries)
open Actual.Ancestor.Marginal.Grade (quotient)
open Actual.Update.Power (Pair)
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Potential.Posterior (norm_scale norm_sum crop Envelope tableAt channel)
open Actual.Reverse (normAt)
open Backward (covariance)
open Actual.Jet (curve)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N n r d s k j u : ℕ} {δ D E ρ : ℝ}
    {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (y : ℕ → Pair A u)

def size (n : ℕ) (t : ℝ) := 1 + ∑ i : Fin n, |t^(i.val+1)|

theorem size_one (n : ℕ) (t : ℝ) : 1 ≤ size n t :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

theorem curve_cost (hk : 0 < k) (hD : 1 ≤ D) (h : ∀ i < j, Decays q k δ D (y i).1)
    (t : ℝ) : Decays q k δ (size j t*D) (curve y j t).1 := by
  rw [curve,Prod.fst_sum]
  simp only [Prod.smul_fst]
  have he (i : Fin j) (_ : i ∈ univ) := (h i.val i.isLt).scale (t^(i.val+1))
  refine (Decays.sum (D := fun i : Fin j => |t^(i.val+1)| * D)
    (f := fun i : Fin j => t^(i.val+1) • (y i.val).1) he hk).mono le_rfl le_rfl ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans hD)

def payment (j d : ℕ) := ∑ t ∈ range (d^2+1),
    |Actual.Update.Power.weight (d^2) d t| * size d t^(j+1)

theorem payment_nonneg (j d : ℕ) : 0 ≤ payment j d :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans (size_one _ _)) _)

def reserve (j : ℕ) := (∑ d ∈ range (j+1), payment j d)+1

theorem reserve_pos (j : ℕ) : 0 < reserve j :=
  add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => payment_nonneg _ _) one_pos

theorem enough (h : d ≤ j) : payment j d ≤ reserve j :=
  (single_le_sum (f := payment j) (fun _ _ => payment_nonneg _ _) (mem_range_succ_iff.mpr h)).trans
    (le_add_of_nonneg_right zero_le_one)

theorem uniform_sum (hk : 0 < k) (hd : d ≤ j) {B : ℝ} (hB : 0 ≤ B)
    (G : ℕ → Word A N → ℝ) (h : ∀ i ≤ d, normAt z k (G i) ≤ B) :
    normAt z k (∑ i ∈ range (d+1), G i) ≤ ((j:ℝ)+1)*B := by
  refine (norm_sum z hk _ _).trans
    ((sum_le_card_nsmul _ _ _ (fun i hi => h i (mem_range_succ_iff.mp hi))).trans ?_)
  simp only [card_range,nsmul_eq_mul,Nat.cast_succ]
  exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hd) le_rfl) hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far
end
