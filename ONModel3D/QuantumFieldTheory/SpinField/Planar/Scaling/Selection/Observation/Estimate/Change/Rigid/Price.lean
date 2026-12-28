module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Motion.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Derivative

/-! # Posterior comparison for an arbitrary number of exterior marks -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Posterior
open Mesh.Chain (MeanAbs observedTable Jet Potential)
open Mesh.Chain.Detector (joint)
open Mesh.Root (Trim Nets)
open Response.Probe (Sample Bounds normal unitMixed)
open Equator.Trace.Source.Local

variable {I J : Type} [Fintype I] [Fintype J] {a B D E t : ℝ}

/-- The moment of the whole marked word is independent of the number
of ordinary labels on a retained table. -/
def coefficient (a B c : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (Cluster.meanCost a B) *
    Real.sqrt (Real.sqrt (4 * mixedCost a B ^ 2 * Cluster.scaleCost a B) *
      Real.sqrt (Report.markCost a B c n))

theorem coefficient_nonneg (a B c : ℝ) (n : ℕ) : 0 ≤ coefficient a B c n := by
  unfold coefficient
  positivity

def price (a B c : ℝ) (n : ℕ) (D E : ℝ) : ℝ :=
  coefficient a B c n * (D + D) ^ 4 * Real.sqrt (Real.sqrt E)

theorem price_nonneg (a B c : ℝ) (n : ℕ) (D E : ℝ) : 0 ≤ price a B c n D E := by
  have hc := coefficient_nonneg a B c n
  unfold price
  positivity

private theorem fourth {X : ℝ} (hx : 0 ≤ X) (Y L : ℝ) :
    Real.sqrt (Real.sqrt (X * L ^ 8) * Real.sqrt Y) =
      Real.sqrt (Real.sqrt X * Real.sqrt Y) * L ^ 2 := by
  rw [show L ^ 8 = (L ^ 4) ^ 2 by ring, Real.sqrt_mul hx, Real.sqrt_sq (by positivity),
    mul_right_comm, Real.sqrt_mul (by positivity), show L ^ 4 = (L ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

theorem gap_le (ha : 0 < a) (hB : 1 ≤ B) (c : ℝ) (n : ℕ)
    (hi : Grid.dimension I ≤ D) (hj : Grid.dimension J ≤ D) (ht : t ≤ E) :
    Report.price (2 * (Response.Probe.mixedPrice a B I + Response.Probe.mixedPrice a B J))
      (Report.markCost a B c n) (Trim.meanPrice I J a B t) ≤ price a B c n D E := by
  have hm := Cluster.meanCost_pos ha hB
  have hs := Cluster.scaleCost_pos ha hB
  have hi' := Grid.dimension_pos I
  have hj' := Grid.dimension_pos J
  have hd := hi'.trans_le hi
  have hp : Trim.meanPrice I J a B t ≤
      Cluster.meanCost a B * (D + D) ^ 4 * Real.sqrt E := by
    unfold Trim.meanPrice
    gcongr
  have hq : 2 * (Response.Probe.mixedPrice a B I + Response.Probe.mixedPrice a B J) ≤
      4 * mixedCost a B ^ 2 * Cluster.scaleCost a B * (D + D) ^ 8 := by
    let K := mixedCost a B ^ 2 * (Cluster.scaleCost a B * (D + D) ^ 8)
    have hi'' : Response.Probe.mixedPrice a B I ≤ K := by
      unfold Response.Probe.mixedPrice K
      gcongr
      exact hi.trans (le_add_of_nonneg_right hd.le)
    have hj'' : Response.Probe.mixedPrice a B J ≤ K := by
      unfold Response.Probe.mixedPrice K
      gcongr
      exact hj.trans (le_add_of_nonneg_right hd.le)
    exact (mul_le_mul_of_nonneg_left (add_le_add hi'' hj'') zero_le_two).trans_eq
      (by unfold K; ring)
  unfold Report.price
  refine (mul_le_mul (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hq) (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [fourth (by positivity), Real.sqrt_mul (by positivity : 0 ≤ Cluster.meanCost a B * (D + D) ^ 4),
    Real.sqrt_mul hm.le, show (D + D)^4 = ((D + D)^2)^2 by ring,
    Real.sqrt_sq (by positivity)]
  unfold price coefficient
  ring

theorem far_le (ha : 0 < a) (hB : 1 ≤ B) (c : ℝ) (n : ℕ)
    (hi : Grid.dimension I ≤ D) (ht : t ≤ E) :
    Report.price (Response.Probe.mixedPrice a B I) (Report.markCost a B c n)
      (Trim.meanPrice I I a B t) ≤ price a B c n D E := by
  have hs := Cluster.scaleCost_pos ha hB
  have hm : 0 ≤ Response.Probe.mixedPrice a B I := by
    unfold Response.Probe.mixedPrice
    positivity
  refine le_trans ?_ (gap_le ha hB c n hi hi ht)
  unfold Report.price
  gcongr
  linarith

def channelPrice (h a B c : ℝ) (n : ℕ) (D E : ℝ) : ℝ :=
  h⁻¹ ^ 3 * price a B c n D E

def axisPrice (h a B c : ℝ) (n : ℕ) (D R E : ℝ) : ℝ :=
  (6 * Response.Price.motionSlots R) ^ 3 * (2 * channelPrice h a B c n D E)

def shiftPrice (h a B c : ℝ) (n : ℕ) (D R E : ℝ) : ℝ :=
  (D + 1) * axisPrice h a B c n D R E

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid
end
