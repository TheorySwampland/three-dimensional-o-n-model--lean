module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Preparation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Support
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! Reconstruct a physical preparation from the given field of
finite matrices and the same strictly positive heat gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy
open Equator.Plane (block block_mono)
open Light.Plane (Framed nested nested_le)
open scoped Matrix.Norms.L2Operator

attribute [local irreducible] restrict

namespace Edge

variable (β : Band)
    (i : ℕ) {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (F : ∀ q : ℕ × ℕ, Wave.Layer (i, q) →L[ℂ] Wave.Layer (i, q))
    (x y : Whole β)
    (h : Tendsto (fun q : ℕ × ℕ =>
      ‖F q (restrict β (i, q) x) - restrict β (i, q) y‖) W (𝓝 0))

include β hW h in
set_option maxHeartbeats 800000 in
theorem return_of_strong :
    Tendsto (fun q : ℕ × ℕ => (restrict β (i, q)).adjoint
      (F q (restrict β (i, q) x))) W (𝓝 y) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hreturn : Tendsto (fun q : ℕ × ℕ =>
      ‖(restrict β (i, q)).adjoint (restrict β (i, q) y) - y‖) W (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp (return_limit β (pure i) y)).comp
      (Light.Edge.eventually_row hW i)
  have hsum := h.add hreturn
  rw [zero_add] at hsum
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hsum
  let R := restrict β (i, q)
  change ‖R.adjoint (F q (R x)) - y‖ ≤
    ‖F q (R x) - R y‖ + ‖R.adjoint (R y) - y‖
  refine (norm_sub_le_norm_sub_add_norm_sub _ (R.adjoint (R y)) _).trans (add_le_add ?_ le_rfl)
  rw [← map_sub]
  exact (R.adjoint.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (back_bound β (i, q)))

end Edge

namespace Cone.Position

/-- Realize every row's fixed digit operator with the prescribed spatial
support and common norm bound on the original finite layers. -/
theorem digit_lift (b : ℕ → Band) (U : Ultrafilter ℕ)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {B : ℕ → Finset Sweep.Site} {K : ℝ} {T : Ultra.operators (family b)}
    (hT : ∀ n, Edge.Fixed (b n) (B n) K (T.val n)) :
    ∃ X : Ultra.operators Wave.Layer, Wave.On (Light.Plane.nested U W) (fun n _ => B n) X ∧
      Edge.genuine b W X = T ∧ ∀ p, ‖X.val p‖ ≤ K := by
  classical
  unfold Edge.Fixed at hT
  choose depth M hM hread using hT
  let A (p : Index) : Wave.Layer p →L[ℂ] Wave.Layer p :=
    Light.Edge.Coarse.act (block (depth p.1) (B p.1)) (M p.1) p
  have hnorm (p : Index) : ‖A p‖ ≤ K :=
    (Light.Edge.Coarse.act_bound (M p.1) p).trans (hM p.1)
  let X : Ultra.operators Wave.Layer := ⟨A,K,hnorm⟩
  refine ⟨X,?_,?_,hnorm⟩
  · unfold Wave.On
    apply Light.Plane.eventually_nested.mpr
    refine .of_forall fun i => ?_
    have hfit : ∀ᶠ q : ℕ × ℕ in W, block q.2 (B i) ⊆ Light.Patch.total (i,q) := by
      apply Eventually.filter_mono hW
      apply eventually_curry_iff.mpr
      filter_upwards [Scaling.Equator.Plane.Limit.eventually_layer (B i)] with n hn
      exact .of_forall fun _ => block_mono le_rfl hn
    filter_upwards [hfit,(Light.Edge.digits_row hW).eventually (eventually_ge_atTop (depth i))] with q hb hd
    have hsub : block (depth i) (B i) ⊆ block q.2 (B i) := block_mono hd le_rfl
    obtain ⟨N,hN⟩ := Wave.enlarge hsub hb (M i)
    exact ⟨hb,N,(Light.Edge.Coarse.act_of_subset (M i) (hsub.trans hb)).trans hN⟩
  · apply Subtype.ext
    funext i
    rw [Edge.genuine_apply,← hread i]
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    have hret := Edge.return_of_strong (b i) i hW (fun q => A (i,q)) y
      (Edge.digit (b i) (block (depth i) (B i)) (M i) y)
      ((Edge.digit_strong (b i) _ (M i) (pure i) y).comp (Light.Edge.eventually_row hW i))
    have hlim : Tendsto (fun q : ℕ × ℕ => ⟪restrict (b i) (i,q) x,
        X.val (i,q) (restrict (b i) (i,q) y)⟫_ℂ) W
        (𝓝 ⟪x,Edge.digit (b i) (block (depth i) (B i)) (M i) y⟫_ℂ) := by
      refine ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) hret).congr fun q => ?_
      exact ContinuousLinearMap.adjoint_inner_right (restrict (b i) (i,q)) _ _
    exact tendsto_nhds_unique (Edge.rowWeak_inner (b i) W i X x y) hlim

end Cone.Position

namespace Cone.Physical

/-- Lift a discrete whole-plane preparation to the physical Hilbert space. -/
theorem discrete_prepared (b : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop) {ξ : Ultra.sections (family b)}
    (hξ : Discrete b t ξ) :
    ∃ x, Prepared b (nested_le U hW) ht x ∧
      Ultra.vector U ξ = toWhole b hW ht x := by
  classical
  induction hξ with
  | vacuum =>
    exact ⟨_,.vacuum,(toWhole_origin b hW ht).symm⟩
  | delay _ hs ih =>
    obtain ⟨x,hx,he⟩ := ih
    refine ⟨_,hx.delay hs,?_⟩
    rw [toWhole_heat b hW ht hs,← he,Ultra.operator_vector]
  | insert _ hs hT ih =>
    obtain ⟨x,hx,he⟩ := ih
    obtain ⟨R,K,hR,_,hlocal⟩ := hT
    choose B hB hfixed using hlocal
    obtain ⟨X,hX,hg,_⟩ := Position.digit_lift b U hW hfixed
    have hP : Framed (nested U W) t (fun n _ => B n) :=
      ⟨R,hR,.of_forall fun p => hB p.1⟩
    refine ⟨_,hx.insert hs hP hX,?_⟩
    rw [toWhole_observe_heat b hW ht hs hP hX,hg,← he,
      Ultra.operator_vector,Ultra.operator_vector]

end Cone.Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
