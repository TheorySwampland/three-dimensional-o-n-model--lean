module

public import ONModel3D.StatisticalMechanics.Cylinder.Reading.Convergence
public import ONModel3D.StatisticalMechanics.Cylinder.Reading.Fourier
public import ONModel3D.StatisticalMechanics.Cylinder.Reading.Measurable
import Mathlib.Tactic

/-! The exact second-layer change of variables holds off the zero-mean event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Reading

open Filter
open Direction (column north layerMean)
open Restriction (H)
open Mehler (Label)
open Vacuum (orthogonal)
open scoped Topology Matrix

variable {N L : ℕ+} {S : Finset Label}

theorem normal_combined (u : GroupO N) (y : Square L) {v : Layer N L} (hv : layerMean v ≠ 0) :
    Frame.normal ((Copy.combined u y).symm v) = Frame.act u (Frame.normal v) := by
  rw [combined_symm, Frame.normal_turn u (by rwa [Frame.mean_translate]), Frame.normal_translate]

theorem delta_combined (u : GroupO N) (y : Square L) {v : Layer N L} (hv : layerMean v ≠ 0) :
    delta ((Copy.combined u y).symm v) = orthogonal u (delta v) + offset L u := by
  have hc : orthogonal u (north N).val = (column u).val := rfl
  rw [delta, normal_combined u y hv, Frame.act_val, delta, offset, map_smul,
    map_sub, hc, ← smul_add, sub_add_sub_cancel]

theorem φ_Z (S : Finset Label) (A : ℝ) (u : GroupO N) (y : Square L)
    (s : Layer N L) {v : Layer N L} (hv : layerMean v ≠ 0) :
    φ u y (Z S A (s,v)) = X S A (s, (Copy.combined u y).symm v) := by
  simp only [φ, move, X, Z, delta_combined u y hv, mode_combined]

theorem measurable_φ (S : Finset Label) (u : GroupO N) (y : Square L) :
    Measurable (φ (S:=S) u y) := by
  let _ := borel_full N S
  let _ := borel_space N S
  exact (continuous_φ S u y).measurable

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Reading
end
