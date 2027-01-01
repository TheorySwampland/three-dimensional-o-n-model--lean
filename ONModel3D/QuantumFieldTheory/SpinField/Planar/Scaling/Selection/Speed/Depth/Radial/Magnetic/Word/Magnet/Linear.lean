module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Pair

/-! Linear operations on the measured free cube and its signed wall prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos Growth)
open Selection.Observation.Estimate
open Magnetic.Word.Cube (Good)
open scoped Classical Topology
variable {ν : State} {M C B α b K U : ℝ} {r N s l d k : ℕ} {X Y : Observable}

theorem scale (h : Good r X B) (b : ℝ) : Good r (b • X) (|b| * B) := by
  refine ⟨continuous_const.smul h.1,fun _ _ he => congrArg (b * ·) (h.2.1 he),?_⟩
  simp only [Cube.avg,Pi.smul_apply,smul_eq_mul,mul_pow,integral_const_mul,sq_abs]
  exact mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg b)

theorem combine (h : Good r X B) (g : Good r Y C) (hb : 0 ≤ B) (hc : 0 ≤ C) :
    Good r (X + Y) (2*(B+C)) := by
  have hh : Good r (X + Y - Y) (B+C) := by
    rw [add_sub_cancel_right]
    exact h.enlarge hb (le_add_of_nonneg_right hc)
  exact (g.enlarge hc (le_add_of_nonneg_left hb)).change hh (add_nonneg hb hc) le_rfl

theorem linear (hx : Continuous X) (hy : Continuous Y) (r : ℕ) (b : ℝ) :
    predict r (X - b • Y) = predict r X - b • predict r Y := by
  funext σ
  let μ := (StatisticalMechanics.updateLaw betaChi (box (r-1)) σ).toMeasure
  have hx' := IsBoundedObservable.of_continuous hx
  have hy' := IsBoundedObservable.of_continuous hy
  change (∫ τ, X τ - (b • Y) τ ∂μ) = (∫ τ, X τ ∂μ) - b * ∫ τ, Y τ ∂μ
  rw [integral_sub (hx'.integrable _) ((hy'.smul b).integrable _)]
  simp only [μ,Pi.smul_apply,smul_eq_mul,integral_const_mul]

theorem scaled (r : ℕ) (X : Observable) (b : ℝ) :
    predict r (b • X) = b • predict r X := by
  funext σ
  simp only [predict,gibbsAverage,Pi.smul_apply,smul_eq_mul,integral_const_mul]

theorem tower (hx : Continuous X) (hr : r ≤ N) (b : ℝ) (i : Fin 2) :
    predict N (X - b • Single.center r i) = predict N (X - b • Single.spin i) := by
  have h : Continuous (Single.center r i) :=
    predict_continuous _ ((Single.spin_local r).continuous i)
  rw [linear hx h,linear hx ((Single.spin_local r).continuous i)]
  exact congrArg (predict N X - b • ·) (Single.center_tower (Nat.sub_le_sub_right hr 1) i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
