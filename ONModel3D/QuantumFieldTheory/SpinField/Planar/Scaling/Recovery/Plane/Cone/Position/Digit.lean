module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Reading.Genuine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Nested
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Return
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Support
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! A genuine finite-digit reading on each whole-plane row is realized
by the same finite matrices in the wave layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Plane (block block_mono)
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

attribute [local irreducible] Plane.restrict

/-- Realize every row's fixed digit operator with the prescribed spatial
support and common norm bound on the original finite layers. -/
theorem digit_lift {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (U : Ultrafilter ℕ)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {B : ℕ → Finset Sweep.Site} {K : ℝ} {T : Ultra.operators (Plane.family ν)}
    (hT : ∀ n, Edge.Fixed hν (B n) K (T.val n)) :
    ∃ X : Ultra.operators Wave.Layer, Wave.On (Plane.nested U W) (fun n _ => B n) X ∧
      Edge.genuine ν W X = T ∧ ∀ p, ‖X.val p‖ ≤ K := by
  classical
  unfold Edge.Fixed at hT
  choose depth M hM hread using hT
  let A (p : Index) : Wave.Layer p →L[ℂ] Wave.Layer p :=
    Edge.Coarse.act (block (depth p.1) (B p.1)) (M p.1) p
  have hnorm (p : Index) : ‖A p‖ ≤ K :=
    (Edge.Coarse.act_bound (M p.1) p).trans (hM p.1)
  let X : Ultra.operators Wave.Layer := ⟨A,K,hnorm⟩
  refine ⟨X,?_,?_,hnorm⟩
  · unfold Wave.On
    apply Plane.eventually_nested.mpr
    refine .of_forall fun i => ?_
    have hfit : ∀ᶠ q : ℕ × ℕ in W, block q.2 (B i) ⊆ Patch.total (i,q) := by
      apply Eventually.filter_mono hW
      apply eventually_curry_iff.mpr
      filter_upwards [Scaling.Equator.Plane.Limit.eventually_layer (B i)] with n hn
      exact .of_forall fun _ => block_mono le_rfl hn
    filter_upwards [hfit,(Edge.digits_row hW).eventually (eventually_ge_atTop (depth i))] with q hb hd
    have hsub : block (depth i) (B i) ⊆ block q.2 (B i) := block_mono hd le_rfl
    obtain ⟨N,hN⟩ := Wave.enlarge hsub hb (M i)
    exact ⟨hb,N,(Edge.Coarse.act_of_subset (M i) (hsub.trans hb)).trans hN⟩
  · apply Subtype.ext
    funext i
    rw [Edge.genuine_apply,← hread i]
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    have hret := Edge.return_of_strong hν i hW (fun q => A (i,q)) y
      (Edge.digit hν (block (depth i) (B i)) (M i) y)
      ((Edge.digit_strong hν _ (M i) (pure i) y).comp (Edge.eventually_row hW i))
    have hlim : Tendsto (fun q : ℕ × ℕ => ⟪Plane.restrict ν (i,q) x,
        X.val (i,q) (Plane.restrict ν (i,q) y)⟫_ℂ) W
        (𝓝 ⟪x,Edge.digit hν (block (depth i) (B i)) (M i) y⟫_ℂ) := by
      refine ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) hret).congr fun q => ?_
      exact ContinuousLinearMap.adjoint_inner_right (Plane.restrict ν (i,q)) _ _
    exact tendsto_nhds_unique (Edge.rowWeak_inner ν W i X x y) hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position
end
