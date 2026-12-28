module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Root.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Price.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.More.Definition

/-! Dimension and position bounds for a net carrying an arbitrary
number of external magnetic reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Mesh.Root (Nets Trim)
open Response.Flux (Flat field)
open Response.Root (Contains localTable anchor_error)
open Selection.Observation.Estimate.Discrete.Common
open Stress (position)

namespace Shell

open Response
open Selection.Observation.Estimate.Discrete.Change

abbrev Index (N : Nets) (Q : ℝ) (m : ℕ) := Grid.Net.Index N.k Q ⊕ Fin m

def total (k m : ℕ) (d h : ℝ) : ℝ :=
  (Grid.Net.capacity k * (d + 4) ^ 3 + 2 * m) * h⁻¹ ^ 3

def localSize (k m : ℕ) (M : ℝ) : ℝ :=
  Grid.Net.capacity k * (4 * M) ^ 3 + 2 * m

variable {N : Nets} {b : Bool} {w : Nets.Sample}
    {n m L : ℕ} {x : Fin m → Point 2} {h d Q M : ℝ}

theorem channels (N : Nets) (m : ℕ) (hQ : 1 ≤ Q) :
    Grid.dimension (Index N Q m) ≤ Grid.Net.capacity N.k * Q ^ 3 + 2 * m := by
  have hi := Grid.Net.channels (by linarith [N.hk] : 1 ≤ (N.k : ℝ)) hQ
  refine le_trans ?_ (add_le_add hi (le_refl (2 * (m : ℝ))))
  simp only [Index, Grid.dimension, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem dimension (N : Nets) (m : ℕ) (hh : 0 < h) (hs : h ≤ 1) (hd : 0 < d) :
    Grid.dimension (Index N ((d + 4) / h) m) ≤ total N.k m d h := by
  have hm : 2 * (m : ℝ) ≤ (2 * m) * h⁻¹ ^ 3 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ ((one_le_inv₀ hh).mpr hs))
  refine (channels N m (Price.extent_one hh hs hd)).trans ?_
  unfold total
  rw [add_mul, div_eq_mul_inv, mul_pow, ← mul_assoc]
  exact add_le_add le_rfl hm

theorem positions (hw : Response.Root.phaseIn b w) (hn : 0 < n)
    (hh : 0 < h) (hs : h ≤ 1) (hd : 0 < d) (hℓ : N.length b = n * h)
    (hx : ∀ i, ‖x i‖ ≤ d) (W : Grid.Window) (ν : Grid.Law) (z : Spacing → Spacing)
    (i : Index N ((d + 4) / h) m) :
    ‖(table N b w W ν z n h ((d + 4) / h) x).pos i‖ ≤ Price.span d := by
  rcases i with i|i
  · exact Price.position_le hw hn hh hs hd hℓ i
  · exact (hx i).trans (Price.span_ge hd)

theorem positioned (hw : Response.Root.phaseIn b w) (hn : 0 < n)
    (hh : 0 < h) (hs : h ≤ 1) (hd : 0 < d) (hℓ : N.length b = n * h)
    (hx : ∀ i, ‖x i‖ ≤ d) (hL : 2 * Price.span d ≤ Real.exp L / 32) :
    Positioned N b w n L ((d + 4) / h) x := by
  have hu (p : Point 2) (hp : ‖p‖ ≤ Price.span d) :
      Interaction.radius p ≤ Real.exp L / 32 :=
    (Collision.Ring.radius_le_two_norm p).trans
      ((mul_le_mul_of_nonneg_left hp zero_le_two).trans hL)
  exact ⟨fun i => hu _ (Price.position_le hw hn hh hs hd hℓ i),
    fun i => hu _ ((hx i).trans (Price.span_ge hd))⟩

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
