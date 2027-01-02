module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Close
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Module.Normalize

/-! Test a complete history against observations of both directions. Control on the two unit balls determines the full multilinear series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

section

open Selection.Path.Series (Family)
open Filter Meet Network Resolve
open Arm (Sampling)
open Meet.Weight (Coeff)
open scoped Classical Topology

variable {X D E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w γ : ℕ → ℝ} {n : ℕ} {m j : ℤ}
    {f g : ℕ → Observation X D E}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 1536

variable {η : ℝ} {A B : Family ℕ X (Both (D →L[ℝ] E))} {a b : ℕ → Signal X D E}

def Represents (l : Filter ℕ) (w : ℕ → ℝ) (η : ℝ)
    (A : Family ℕ X (Both (D →L[ℝ] E))) (a : ℕ → Signal X D E) : Prop :=
  ∀ n, Negligible l w (fun _ => η) (reading η A n - a n)

omit [NormedSpace ℝ X] [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem Negligible.at_rate (h : Negligible l w γ f) (i : ℕ) :
    Negligible l w (fun _ => γ i) f := fun m _ => h m i

theorem represents (hw : PositiveScale l w) (hη : 0 < η)
    (h : ∀ n M : ℕ, ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 → ∀ y : D, ‖y‖ ≤ 1 → ∀ t,
      ‖branch t (A s n (fun _ => x)) y - weight η t • a n s x y t‖ ≤ w s^M) :
    Represents l w η A a := by
  intro n m
  refine Order.lower (m := (m.toNat:ℤ)) ?_ hw (by omega)
  intro i
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [h n m.toNat] with s hs x hx y hy t
  rw [one_mul,zpow_natCast]
  change weight η t * ‖unweight η t (A s n (fun _ => x)) y - a n s x y t‖ ≤ _
  rw [← Real.norm_of_nonneg (weight_pos hη t).le,← norm_smul,smul_sub,unweight,
    smul_inv_smul₀ (weight_pos hη t).ne']
  exact hs x hx y hy t

namespace Represents

theorem add (ha : Represents l w η A a) (hb : Represents l w η B b) (hη : 0 < η) :
    Represents l w η (A+B) (a+b) := by
  intro n
  have he : reading η (A+B) n = reading η A n + reading η B n := by
    funext s x y t
    rw [reading,unweight,Pi.add_apply,FormalMultilinearSeries.add_apply,
      _root_.add_apply,map_add,_root_.add_apply,smul_add]
    rfl
  rw [he,Pi.add_apply,show reading η A n + reading η B n - (a n + b n) =
    (reading η A n - a n) + (reading η B n - b n) by abel]
  exact (ha n).add (hb n) (fun _ => hη)

theorem sub (ha : Represents l w η A a) (hb : Represents l w η B b) (hη : 0 < η) :
    Represents l w η (A-B) (a-b) := by
  intro n
  have he : reading η (A-B) n = reading η A n - reading η B n := by
    funext s x y t
    rw [reading,unweight,Pi.sub_apply,FormalMultilinearSeries.sub_apply,
      _root_.sub_apply,map_sub,_root_.sub_apply,smul_sub]
    rfl
  rw [he,Pi.sub_apply,show reading η A n - reading η B n - (a n - b n) =
    (reading η A n - a n) - (reading η B n - b n) by abel]
  exact (ha n).sub (hb n) (fun _ => hη)

theorem replace (ha : Represents l w η A a) (hη : 0 < η)
    (he : ∀ n, Negligible l w (fun _ => η) (a n-b n)) :
    Represents l w η A b := by
  intro n
  rw [← sub_add_sub_cancel (reading η A n) (a n) (b n)]
  exact (ha n).add (he n) (fun _ => hη)

end Represents

end

section

open Filter Meet Network Resolve
open Arm (Sampling)
open Meet.Weight (Coeff)
open scoped Classical Topology

variable {X D E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w γ : ℕ → ℝ} {n : ℕ} {m j : ℤ}
    {f g : ℕ → Observation X D E}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 1536

open NormedSpace Selection.Path.Series

theorem diagonal_bound (A : Coeff X (D →L[ℝ] E) n)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : X, ‖x‖ ≤ 1 → ∀ y : D, ‖y‖ ≤ 1 → ‖A (fun _ => x) y‖ ≤ C) (x : X) :
    ‖A (fun _ => x)‖ ≤ C * ‖x‖^n := by
  have hx : A (fun _ => x) = ‖x‖^n • A (fun _ => normalize x) := by
    simpa only [norm_smul_normalize,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      A.map_smul_univ (fun _ => ‖x‖) (fun _ => normalize x)
  rw [hx,norm_smul,Real.norm_of_nonneg (by positivity),mul_comm]
  refine mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_le_bound _ hC fun y => ?_)
    (by positivity)
  have h₁ : ‖normalize x‖ ≤ 1 := by
    by_cases h : x = 0
    · simp [h]
    exact (norm_normalize h).le
  have h₂ : ‖normalize y‖ ≤ 1 := by
    by_cases h : y = 0
    · simp [h]
    exact (norm_normalize h).le
  have hy := h _ h₁ _ h₂
  let L := A (fun _ => normalize x)
  have he : L y = ‖y‖ • L (normalize y) :=
    (congrArg L (norm_smul_normalize y).symm).trans (map_smul L _ _)
  change ‖L y‖ ≤ _
  rw [he,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg y)

variable {η : ℝ} {A B : Family ℕ X (Both (D →L[ℝ] E))} {a : ℕ → Signal X D E}

theorem Represents.close (hw : PositiveScale l w) (hη : 0 < η)
    (hm : ∀ n, ∀ᶠ s in l, ∀ x, matched ((A-B) s n (fun _ => x)))
    (ha : Represents l w η (A-B) a)
    (he : ∀ n, Negligible l w (fun _ => η) (a n)) :
    Close l w A B := by
  refine Touch.Inverse.close hw hm fun n M => ?_
  have hs : Negligible l w (fun _ => η) (reading η (A-B) n) := by
    rw [← sub_add_cancel (reading η (A-B) n) (a n)]
    exact (ha n).add (he n) (fun _ => hη)
  filter_upwards [hw.pos,hs.test hw 0 M] with s h hp x t
  refine diagonal_bound ((branch t).compContinuousMultilinearMap ((A-B) s n))
    (pow_pos h _).le ?_ x
  intro z hz y hy
  change ‖branch t ((A-B) s n (fun _ => z)) y‖ ≤ _
  rw [← cancel_weight hη]
  exact hp z hz y hy t

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
