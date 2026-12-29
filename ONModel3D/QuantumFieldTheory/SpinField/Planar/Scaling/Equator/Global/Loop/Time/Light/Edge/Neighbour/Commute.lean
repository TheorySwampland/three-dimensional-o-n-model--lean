module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Return
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! # Exterior row limits commute with fixed-digit readings inside the region -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator
open Equator.Plane (Bit block block_mono mem_block)
open Equator.Plane.Bridge (Config Row)
open NonGaussian (betaChi)
open Light.Plane

variable {ν : ProbabilityMeasure Config} {W : Ultrafilter (ℕ × ℕ)} {i : ℕ}
  {B : Finset UniqueCFT.Entropy.Sweep.Site} {Y : Ultra.operators Wave.Layer}

attribute [local irreducible] Plane.restrict

set_option maxHeartbeats 1000000 in
theorem digit_commute_rowWeak (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (hY : rowOutside W Y i B)
    (s : Finset Bit) (hs : ∀ j ∈ s, j.1 ∈ B) (M : Matrix (Row s) (Row s) ℂ) :
    Commute (digit hν s M) (rowWeak ν W i Y) := by
  let X : Ultra.operators Wave.Layer :=
    ⟨Coarse.act s M, ⟨‖M‖, Coarse.act_bound M⟩⟩
  have hfit : ∀ᶠ q : ℕ × ℕ in W, block q.2 B ⊆ Patch.total (i, q) := by
    apply Eventually.filter_mono hW
    apply eventually_curry_iff.mpr
    filter_upwards [Equator.Plane.Limit.eventually_layer B] with n hn
    exact .of_forall fun _ => block_mono le_rfl hn
  have hX : rowOn W X i B := by
    filter_upwards [hfit, (digits_row hW).eventually (avoid s)] with q hb hd
    have hsub : s ⊆ block q.2 B := fun j hj => mem_block.mpr ⟨hs j hj, hd j hj⟩
    obtain ⟨N, hN⟩ := Wave.enlarge hsub hb M
    exact ⟨hb, N, (Coarse.act_of_subset M (hsub.trans hb)).trans hN⟩
  have hDigit : rowWeak ν W i X = digit hν s M := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    have hret := return_of_strong hν i hW (fun q => Coarse.act s M (i, q)) y (digit hν s M y)
      ((digit_strong hν s M (pure i) y).comp (eventually_row hW i))
    have hlim : Tendsto (fun q : ℕ × ℕ => ⟪restrict ν (i, q) x,
        X.val (i, q) (restrict ν (i, q) y)⟫_ℂ) W (𝓝 ⟪x, digit hν s M y⟫_ℂ) := by
      refine ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) hret).congr fun q => ?_
      exact ContinuousLinearMap.adjoint_inner_right (restrict ν (i, q)) _ _
    exact tendsto_nhds_unique (rowWeak_inner ν W i X x y) hlim
  have hchains : rowWeak ν W i (chain X Y) = rowWeak ν W i (chain Y X) := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    refine tendsto_nhds_unique (chain_inner ν W i X Y x y)
      ((chain_inner ν W i Y X x y).congr' ?_)
    filter_upwards [rowOutside_commute hX hY] with q hq
    have he : Y.val (i, q) (X.val (i, q) (restrict ν (i, q) y)) =
        X.val (i, q) (Y.val (i, q) (restrict ν (i, q) y)) :=
      DFunLike.congr_fun hq.eq.symm _
    rw [he]
  rw [← hDigit]
  show rowWeak ν W i X * rowWeak ν W i Y = rowWeak ν W i Y * rowWeak ν W i X
  rw [← row_chain_reverse hν hW hX hY, ← row_chain hν hW hX hY]
  exact hchains

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
