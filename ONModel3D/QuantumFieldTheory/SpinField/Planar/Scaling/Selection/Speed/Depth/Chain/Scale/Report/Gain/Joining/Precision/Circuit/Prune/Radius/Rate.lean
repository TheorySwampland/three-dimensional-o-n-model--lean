module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Radius.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Reserve
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose the earlier test rate after the future geometry is known, reserving half of the internal exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Radius
open Network Network.Volume
open QFTInfra.Foundation (Point)
open scoped Classical

variable {H B η : ℝ}

def branchRate (η B : ℝ) := min (1/10^12) (η/2*Flow.gapRate B)

def earlierRate (H η B : ℝ) := branchRate η B / (2*(1+reachRate H))

theorem branchRate_pos (hη : 0 < η) (B : ℝ) : 0 < branchRate η B :=
  lt_min (by norm_num) (mul_pos (half_pos hη) (Flow.gapRate_pos B))

theorem branchRate_small (η B : ℝ) : branchRate η B ≤ 1/10^12 := min_le_left _ _

theorem branchRate_gap (η B : ℝ) : branchRate η B ≤ η/2*Flow.gapRate B := min_le_right _ _

theorem earlierRate_pos (hH : 0 ≤ H) (hη : 0 < η) (B : ℝ) :
    0 < earlierRate H η B :=
  div_pos (branchRate_pos hη B) (mul_pos zero_lt_two (add_pos one_pos (reachRate_pos hH)))

theorem earlierRate_small (hH : 0 ≤ H) (hη : 0 < η) (B : ℝ) :
    earlierRate H η B ≤ 1 := by
  have hr := reachRate_pos hH
  have h₁ : (1:ℝ) ≤ 2*(1+reachRate H) := by linarith only [hr]
  exact (div_le_self (branchRate_pos hη B).le h₁).trans
    ((branchRate_small _ _).trans (by norm_num))

theorem earlierRate_fits (hH : 0 ≤ H) (hη : 0 < η) (B : ℝ) :
    earlierRate H η B * reachRate H ≤ branchRate η B / 2 := by
  have hr := reachRate_pos hH
  have h := earlierRate_pos hH hη B
  have he : earlierRate H η B * (2*(1+reachRate H)) = branchRate η B :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [he,h]

variable {I J T : Type} {κ : I → Type}
    [Fintype I] [Fintype J] [Fintype T] [∀ i, Fintype (κ i)]
    {y : ∀ i, κ i → Point 2} {s : ∀ i, κ i → ℝ} {R : I → ℝ}
    {z : J → Point 2} {a : J → ℝ} {p : T → Spot}

theorem Wide.earlier (hp : Wide p) (h : ∀ t, Reaches y s z a H (p t))
    (hH : 0 ≤ H) (hη : 0 < η) (B : ℝ)
    (hy : Rooted y R z a) (ha : ∀ j, 0 < a j) (hs : ∀ i k, 0 < s i k) :
    earlierRate H η B * bill p ≤
      branchRate η B / 2 * (expense z a + ∑ i, omega (y i) (s i) (R i)) := by
  refine (mul_le_mul_of_nonneg_left (hp.bill_split h hH hy ha hs)
    (earlierRate_pos hH hη B).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (earlierRate_fits hH hη B)
    (add_nonneg (expense_nonneg _ _) (Finset.sum_nonneg fun _ _ => Volume.nonneg _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
