module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Neighbour.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Heat.Displaced
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Heat.Displaced

/-! Exact displaced limits of separated readings on each thermal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Heat

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data block layer block_mono)
open Equator.Plane.Bridge (Config Row hit)
open Length (Band)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open scoped Topology InnerProductSpace

open Ultra Recover
open Light.Plane (rowOn)
open Light.Edge (eventually_row rowOn_dagger)

open Frequency
open Light.Edge (chain rowOutside)
open Light.Edge.Heat (inner_displaced)
attribute [local irreducible] restrict

variable (β : Band) {W : Ultrafilter (ℕ × ℕ)} {i : ℕ}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {B : Finset Sweep.Site} {X Y : operators Wave.Layer}

include hW in
set_option maxHeartbeats 1000000 in
/-- A fixed-row limit of an adjacent product persists after adding outer heat powers. -/
theorem zero_limit (X Y : operators Wave.Layer)
    (hXY : ∀ x y : Whole β, Tendsto (fun q : ℕ × ℕ =>
      ⟪restrict β (i, q) x, X.val (i, q) (Y.val (i, q) (restrict β (i, q) y))⟫_ℂ) W
      (𝓝 ⟪x, rowWeak β W i X (rowWeak β W i Y y)⟫_ℂ))
    (x y : Whole β) (a b : ℕ) :
    Tendsto (fun q : ℕ × ℕ =>
      ⟪restrict β (i, q) x, (transfer β (i, q) ^ a * X.val (i, q) *
        Y.val (i, q) * transfer β (i, q) ^ b) (restrict β (i, q) y)⟫_ℂ) W
      (𝓝 ⟪x, (step β ^ a * rowWeak β W i X * rowWeak β W i Y * step β ^ b) y⟫_ℂ) := by
  have hZ (q : ℕ × ℕ) :
      ‖X.val (i, q) * Y.val (i, q)‖ ≤ X.property.choose * Y.property.choose :=
    (norm_mul_le _ _).trans (mul_le_mul (X.property.choose_spec (i, q))
      (Y.property.choose_spec (i, q)) (norm_nonneg _)
      ((norm_nonneg (X.val (i, q))).trans (X.property.choose_spec (i, q))))
  simpa only [mul_assoc] using
    outer_limit β hW (fun q => X.val (i, q) * Y.val (i, q)) hZ
      (rowWeak β W i X * rowWeak β W i Y) hXY x y a b

include hW in
set_option maxHeartbeats 1000000 in
/-- The two adjacent-product limits supply the constant terms of the displaced polynomial. -/
theorem displaced_limit {B : Finset Sweep.Site} {X : operators Wave.Layer}
    (hX : rowOn W X i B) (Y : operators Wave.Layer)
    (hXY : ∀ x y : Whole β, Tendsto (fun q : ℕ × ℕ =>
      ⟪restrict β (i, q) x, X.val (i, q) (Y.val (i, q) (restrict β (i, q) y))⟫_ℂ) W
      (𝓝 ⟪x, rowWeak β W i X (rowWeak β W i Y y)⟫_ℂ))
    (hYX : ∀ x y : Whole β, Tendsto (fun q : ℕ × ℕ =>
      ⟪restrict β (i, q) x, Y.val (i, q) (X.val (i, q) (restrict β (i, q) y))⟫_ℂ) W
      (𝓝 ⟪x, rowWeak β W i Y (rowWeak β W i X y)⟫_ℂ))
    (x y : Whole β) (odd : Bool) (m L : ℕ) :
    Tendsto (fun q : ℕ × ℕ => ⟪restrict β (i, q) x,
      displaced (transfer β (i, q)) (X.val (i, q)) (Y.val (i, q)) odd m L
        (restrict β (i, q) y)⟫_ℂ) W
      (𝓝 ⟪x, displaced (step β) (rowWeak β W i X) (rowWeak β W i Y) odd m L y⟫_ℂ) := by
  let A := step β
  let T (q : ℕ × ℕ) := transfer β (i, q)
  let R (q : ℕ × ℕ) := restrict β (i, q)
  let P := rowWeak β W i X
  let Q := rowWeak β W i Y
  have hf (j : ℕ) : Tendsto (fun q : ℕ × ℕ =>
      ⟪R q x, (T q^(L-j) * X.val (i, q) * T q^j * Y.val (i, q) * T q^L) (R q y)⟫_ℂ) W
      (𝓝 ⟪x, (A^(L-j) * P * A^j * Q * A^L) y⟫_ℂ) := by
    obtain rfl | hj := j.eq_zero_or_pos
    · simpa only [pow_zero, mul_one] using zero_limit β hW X Y hXY x y (L-0) L
    · exact forward_limit β hW hX Y x y (L-j) L j hj
  have hr (j : ℕ) : Tendsto (fun q : ℕ × ℕ =>
      ⟪R q x, (T q^L * Y.val (i, q) * T q^j * X.val (i, q) * T q^(L-j)) (R q y)⟫_ℂ) W
      (𝓝 ⟪x, (A^L * Q * A^j * P * A^(L-j)) y⟫_ℂ) := by
    obtain rfl | hj := j.eq_zero_or_pos
    · simpa only [pow_zero, mul_one] using zero_limit β hW Y X hYX x y L (L-0)
    · exact reverse_limit β hW hX Y x y L (L-j) j hj
  have hfs := tendsto_finsetSum (Finset.range (100*m+1)) fun j _ =>
    (hf j).const_mul ((test odd m).coeff j)
  have hrs := tendsto_finsetSum (Finset.range (100*m+1)) fun j _ =>
    (hr j).const_mul (Frequency.phase odd * (test odd m).coeff j)
  simp only [inner_displaced]
  exact hfs.sub hrs

include hW in
set_option maxHeartbeats 1000000 in
theorem whole_limit
    (hX : rowOn W X i B) (hY : rowOutside W Y i B)
    (x y : Whole β) (odd : Bool) (m L : ℕ) :
    Tendsto (fun q : ℕ × ℕ => ⟪restrict β (i, q) x,
      displaced (transfer β (i, q)) (X.val (i, q)) (Y.val (i, q)) odd m L
        (restrict β (i, q) y)⟫_ℂ) W
      (𝓝 ⟪x, displaced (step β) (rowWeak β W i X) (rowWeak β W i Y) odd m L y⟫_ℂ) := by
  refine displaced_limit β hW hX Y ?_ ?_ x y odd m L
  · intro a b
    simpa only [row_chain_reverse β hW hX hY, mul_apply_eq_comp] using chain_inner β W i X Y a b
  · intro a b
    simpa only [row_chain β hW hX hY, mul_apply_eq_comp] using chain_inner β W i Y X a b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Heat
end
