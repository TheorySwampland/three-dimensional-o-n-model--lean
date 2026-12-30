module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Neighbour.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Realize
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! Exterior row limits commute with every genuine interior matrix. -/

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

open Equator.Plane (mem_block)
open Light.Edge (digits_row)

set_option maxHeartbeats 1000000 in
theorem digit_commute_rowWeak (β : Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (hY : rowOutside W Y i B)
    (s : Finset Bit) (hs : ∀ j ∈ s, j.1 ∈ B) (M : Matrix (Row s) (Row s) ℂ) :
    Commute (digit β s M) (rowWeak β W i Y) := by
  let X : Ultra.operators Wave.Layer :=
    ⟨Light.Edge.Coarse.act s M, ⟨‖M‖, Light.Edge.Coarse.act_bound M⟩⟩
  have hfit : ∀ᶠ q : ℕ × ℕ in W, block q.2 B ⊆ Patch.total (i, q) := by
    apply Eventually.filter_mono hW
    apply eventually_curry_iff.mpr
    filter_upwards [Equator.Plane.Limit.eventually_layer B] with n hn
    exact .of_forall fun _ => block_mono le_rfl hn
  have hX : rowOn W X i B := by
    filter_upwards [hfit, (digits_row hW).eventually (avoid s)] with q hb hd
    have hsub : s ⊆ block q.2 B := fun j hj => mem_block.mpr ⟨hs j hj, hd j hj⟩
    obtain ⟨N, hN⟩ := Wave.enlarge hsub hb M
    exact ⟨hb, N, (Light.Edge.Coarse.act_of_subset M (hsub.trans hb)).trans hN⟩
  have hDigit : rowWeak β W i X = digit β s M := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    have hret := return_of_strong β i hW (fun q => Light.Edge.Coarse.act s M (i, q)) y (digit β s M y)
      ((digit_strong β s M (pure i) y).comp (eventually_row hW i))
    have hlim : Tendsto (fun q : ℕ × ℕ => ⟪restrict β (i, q) x,
        X.val (i, q) (restrict β (i, q) y)⟫_ℂ) W (𝓝 ⟪x, digit β s M y⟫_ℂ) := by
      refine ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) hret).congr fun q => ?_
      exact ContinuousLinearMap.adjoint_inner_right (restrict β (i, q)) _ _
    exact tendsto_nhds_unique (rowWeak_inner β W i X x y) hlim
  have hchains : rowWeak β W i (chain X Y) = rowWeak β W i (chain Y X) := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    refine tendsto_nhds_unique (chain_inner β W i X Y x y)
      ((chain_inner β W i Y X x y).congr' ?_)
    filter_upwards [rowOutside_commute hX hY] with q hq
    have he : Y.val (i, q) (X.val (i, q) (restrict β (i, q) y)) =
        X.val (i, q) (Y.val (i, q) (restrict β (i, q) y)) :=
      DFunLike.congr_fun hq.eq.symm _
    rw [he]
  rw [← hDigit]
  show rowWeak β W i X * rowWeak β W i Y = rowWeak β W i Y * rowWeak β W i X
  rw [← row_chain_reverse β hW hX hY, ← row_chain β hW hX hY]
  exact hchains

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge
end
