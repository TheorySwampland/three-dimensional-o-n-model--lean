module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Radius.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Price.Discount

/-! One discount controls every separated product of field legs in the same array of slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Chain.Scale.Report.Gain.Joining
open Precision.Circuit.Prune.Radius
open Reference Network Network.Volume
open Recovery.Letter
open QFTInfra.Foundation (Point)
open scoped Classical

variable {I J : Type} {κ : I → Type} {H B η : ℝ}
    [Fintype I] [Fintype J] [∀ i, Fintype (κ i)]
    {y : ∀ i, κ i → Point 2} {s : ∀ i, κ i → ℝ} {R : I → ℝ}
    {z : J → Point 2} {a : J → ℝ}
    {A : Type} [Fintype A] {V : Reader (A × Tag.Bits)}
    {μ : FieldLaw 2} {δ t K d : ℝ}

def branchCost (η B : ℝ) (z : J → Point 2) (a : J → ℝ) (y : ∀ i, κ i → Point 2)
    (s : ∀ i, κ i → ℝ) (R : I → ℝ) :=
  branchRate η B * (expense z a + ∑ i, omega (y i) (s i) (R i))

omit [∀ i, Fintype (κ i)] in
theorem branchCost_nonneg (hη : 0 < η) (B : ℝ) (z : J → Point 2) (a : J → ℝ)
    (y : ∀ i, κ i → Point 2) (s : ∀ i, κ i → ℝ) (R : I → ℝ) :
    0 ≤ branchCost η B z a y s R :=
  mul_nonneg (branchRate_pos hη _).le
    (add_nonneg (expense_nonneg z a) (Finset.sum_nonneg fun _ _ => Volume.nonneg _ _ _))

theorem Squares.funded (h : Squares μ V δ t (earlierRate H η B) K) (hH : 0 ≤ H)
    (hη : 0 < η) (hy : Rooted y R z a) (ha : ∀ j, 0 < a j) (hs : ∀ i k, 0 < s i k)
    (hd : branchCost η B z a y s R ≤ d) :
    Precision.Forest.Second (Shield.Raw.Gate.discount μ.toMeasure d)
      (Leg (Reaches y s z a H) μ V δ t K) := by
  refine h.second fun p hp hr => (hp.earlier hr hH hη B hy ha hs).trans ?_
  exact (mul_le_mul_of_nonneg_right (half_le_self (branchRate_pos hη _).le)
    (add_nonneg (expense_nonneg _ _) (Finset.sum_nonneg fun _ _ =>
      Volume.nonneg _ _ _))).trans hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
