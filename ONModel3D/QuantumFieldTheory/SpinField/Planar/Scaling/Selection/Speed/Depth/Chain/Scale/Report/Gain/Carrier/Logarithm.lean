module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Density
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For the same local energy on two nested boxes, changing the
exterior log weight costs only the conditional density error.
The correction itself reads no letter from the prescribed center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset MeasureTheory Reference
open Meet.Reading (project positive)
open Meet.Taylor (loss table)
open Real (log)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {κ : ℝ} {W V S : Finset Site}

def amend (p : Letters A) (h : W ⊆ V) (S : Finset Site)
    (G : (↥(V \ S) → A) → ℝ) (z : ↥(V \ S) → A) :=
  G z + log (entries p (W \ S) (project (sdiff_subset_sdiff h (Subset.refl S)) z)) -
    log (entries p (V \ S) z)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem amend_identity (hp : ∀ B x, 0 < entries p B x) (h : W ⊆ V) (S : Finset Site)
    (F : (↥W → A) → ℝ) (G : (↥(V \ S) → A) → ℝ) (x : ↥V → A) :
    log (entries p W (project h x)) - F (project h x) - amend p h S G (project sdiff_subset x) =
      (log (entries p V x) - F (project h x) - G (project sdiff_subset x)) -
      (log (inside p V S x) - log (inside p W S (project h x))) := by
  unfold amend inside
  rw [Real.log_div (hp _ _).ne' (hp _ _).ne',Real.log_div (hp _ _).ne' (hp _ _).ne']
  have he : project (sdiff_subset_sdiff h (Subset.refl S))
      (project sdiff_subset x) = project sdiff_subset (project h x) := rfl
  rw [he]
  ring

theorem amend_moment (hκ : 0 < κ) (hp : Lower p κ) (h : W ⊆ V) (hS : S ⊆ W)
    {k : ℕ} (hk : 0 < k) (F : (↥W → A) → ℝ) (G : (↥(V \ S) → A) → ℝ) :
    (table p (positive hp hκ) V).mean (fun x =>
      |log (entries p W (project h x)) - F (project h x) -
        amend p h S G (project sdiff_subset x)| ^ k) ≤
      2^(k-1) * ((table p (positive hp hκ) V).mean (fun x =>
        |log (entries p V x) - F (project h x) - G (project sdiff_subset x)| ^ k) +
        loss κ S ^ k * discrepancy p h S) := by
  let q := table p (positive hp hκ) V
  let E := fun x => log (entries p V x) - F (project h x) - G (project sdiff_subset x)
  let D := fun x => log (inside p V S x) - log (inside p W S (project h x))
  have he := density_moment hκ hp h hS hk
  calc
    _ ≤ q.mean (fun x => 2^(k-1) * (|E x| ^ k + |D x| ^ k)) := by
      refine q.mean_mono fun x => ?_
      rw [amend_identity (positive hp hκ)]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sub (E x) (D x)) k).trans
        (add_pow_le (abs_nonneg _) (abs_nonneg _) k)
    _ = 2^(k-1) * (q.mean (fun x => |E x| ^ k) + q.mean (fun x => |D x| ^ k)) := by
      rw [q.mean_const_mul,q.mean_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
