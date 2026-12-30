module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Neighbour.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Neighbour.Two
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Neighbour.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Neighbour.Two

/-! Bounds on displaced matrix elements of two finite digit operators
pass to the two genuine row limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data block layer block_mono)
open Equator.Plane.Bridge (Config Row hit)
open Length (Band)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open scoped Topology InnerProductSpace

open Light.Plane (rowOn atom)
open Light.Edge (Reduced eventually_row eventually_bits rowOutside rowOutside_dagger
  rowOutside_smooth rowOutside_commute rowOn_dagger chain dagger_chain bound_product
  budget tendsto_budget avoid row_reduced)
open Ultra
open scoped Matrix.Norms.L2Operator

attribute [local irreducible] restrict sampleAtom

variable {W : Ultrafilter (ℕ × ℕ)} {B : Finset Sweep.Site} {i : ℕ}
  {s t : Finset Bit} {X Y : operators Wave.Layer} {K J : ℝ} {d : ℕ}

open Frequency
open Light.Edge (displaced_inner_tendsto displaced_inner_right)

variable {R C : ℝ}

section

set_option maxHeartbeats 900000 in
theorem displaced_rowWeak_bound (β : Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hK : ∀ p, ‖X.val p‖ ≤ K)
    (Y : Whole β →L[ℂ] Whole β) (odd : Bool) (m L : ℕ)
    (hBound : ∀ T, Fixed β B K T → ‖displaced (step β) T Y odd m L‖ ≤ C) :
    ‖displaced (step β) (rowWeak β W i X) Y odd m L‖ ≤ C := by
  obtain ⟨T, hT, htr⟩ := truncations β hW hX hK
  let D := displaced (step β) (rowWeak β W i X) Y odd m L
  let D' (d : ℕ) := displaced (step β) (T d) Y odd m L
  have hD (d : ℕ) : ‖D' d‖ ≤ C := hBound (T d) (hT d)
  have hC : 0 ≤ C := (norm_nonneg (D' 0)).trans (hD 0)
  have hlim (x y : Whole β) :
      Tendsto (fun d => ⟪x, D' d y⟫_ℂ) atTop (𝓝 ⟪x, D y⟫_ℂ) :=
    displaced_inner_tendsto (step β) Y odd m L
      (truncated_weak β hW hK htr (fun d => Fixed.bound β (hT d))) x y
  change ‖D‖ ≤ C
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hC fun x y hx hy => ?_
  refine (RCLike.re_le_norm _).trans ?_
  rw [norm_inner_symm]
  apply le_of_tendsto (hlim y x).norm
  refine .of_forall fun d => ?_
  calc
    _ ≤ ‖y‖ * ‖D' d x‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖D' d‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((D' d).le_opNorm x) (norm_nonneg _)
    _ = ‖D' d‖ := by rw [hx, hy, mul_one, one_mul]
    _ ≤ C := hD d

end

variable {E : Finset Sweep.Site}

set_option maxHeartbeats 900000 in
/-- A bound for all fixed replacements of the right insertion passes to its row limit. -/
theorem displaced_rowWeak_right (β : Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hY : rowOn W Y i E) (hJ : ∀ p, ‖Y.val p‖ ≤ J)
    (T : Whole β →L[ℂ] Whole β) (odd : Bool) (m L : ℕ)
    (hBound : ∀ S, Fixed β E J S → ‖displaced (step β) T S odd m L‖ ≤ R) :
    ‖displaced (step β) T (rowWeak β W i Y) odd m L‖ ≤ R := by
  obtain ⟨S, hS, htr⟩ := truncations β hW hY hJ
  let D := displaced (step β) T (rowWeak β W i Y) odd m L
  let D' (d : ℕ) := displaced (step β) T (S d) odd m L
  have hD (d : ℕ) : ‖D' d‖ ≤ R := hBound (S d) (hS d)
  have hR : 0 ≤ R := (norm_nonneg (D' 0)).trans (hD 0)
  have hlim (x y : Whole β) :
      Tendsto (fun d => ⟪x, D' d y⟫_ℂ) atTop (𝓝 ⟪x, D y⟫_ℂ) :=
    displaced_inner_right (step β) T odd m L
      (truncated_weak β hW hJ htr (fun d => Fixed.bound β (hS d))) x y
  change ‖D‖ ≤ R
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hR fun x y hx hy => ?_
  refine (RCLike.re_le_norm _).trans ?_
  rw [norm_inner_symm]
  apply le_of_tendsto (hlim y x).norm
  refine .of_forall fun d => ?_
  calc
    _ ≤ ‖y‖ * ‖D' d x‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖D' d‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((D' d).le_opNorm x) (norm_nonneg _)
    _ = ‖D' d‖ := by rw [hx, hy, mul_one, one_mul]
    _ ≤ R := hD d

/-- A common bound for all fixed replacements passes to both row limits. -/
theorem displaced_rows_bound (β : Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hY : rowOn W Y i E)
    (hK : ∀ p, ‖X.val p‖ ≤ K) (hJ : ∀ p, ‖Y.val p‖ ≤ J) (odd : Bool) (m L : ℕ)
    (hBound : ∀ T S, Fixed β B K T → Fixed β E J S →
      ‖displaced (step β) T S odd m L‖ ≤ R) :
    ‖displaced (step β) (rowWeak β W i X) (rowWeak β W i Y) odd m L‖ ≤ R := by
  apply displaced_rowWeak_right β hW hY hJ (rowWeak β W i X) odd m L
  intro S hS
  exact displaced_rowWeak_bound β hW hX hK S odd m L (fun T hT => hBound T S hT hS)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge
end
