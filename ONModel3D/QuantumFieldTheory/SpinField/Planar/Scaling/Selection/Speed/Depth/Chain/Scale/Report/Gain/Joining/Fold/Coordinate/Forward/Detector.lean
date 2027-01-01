module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Pullback

/-! A finite detector pays a fixed price for differences of the tested pushed rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward

open Filter Finset Reference Meet Meet.Reading
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {S R j : ℕ → ℕ}


open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {m : ℕ} {K : Channel (width m) A}


open Overlap (pushTest)

variable {n : ℕ} {T : Finset Site}


def price (D : Detector A X) := ∑ x, ‖D.test x‖

omit [TopologicalSpace A] [DiscreteTopology A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
  [FiniteDimensional ℝ X] [NormedSpace ℝ X] in
theorem price_nonneg (D : Detector A X) : 0 ≤ price D := sum_nonneg fun _ _ => norm_nonneg _

omit [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ X] in
theorem detector (hc : Mixing.Interior K) (D : Detector A X) (ht : D.sites ⊆ box n)
    (L M : Test.Dual A) {δ : ℝ}
    (h : ∀ f : Reverse.Test A n, (∀ u, |f u| ≤ 1) →
      |Window.evaluate (combine n m) (pushTest hc n f) L - Window.evaluate n f M| ≤ δ) :
    ‖(Test.tests A).cylinders.operator (D.pull K) L -
        (Test.tests A).cylinders.operator D M‖ ≤ price D * δ := by
  rw [Meet.Detection.Cylinders.operator_apply,Meet.Detection.Cylinders.operator_apply]
  simp only [Detector.eval,Detector.pull,smul_sum,smul_smul]
  rw [Finset.sum_comm,← sum_sub_distrib,price,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sum_smul,← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  change |(∑ y, L ((Test.tests A).word (K.support D.sites) y) * (K.block D.sites y).mass x) -
    M ((Test.tests A).word D.sites x)| ≤ δ
  rw [pull_eval hc ht,output_eval ht]
  refine h _ fun u => ?_
  simp only [Function.comp_apply,Pi.single_apply]
  split <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward
end
