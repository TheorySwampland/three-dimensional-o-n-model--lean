module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Inverse
import Mathlib.Tactic.NormNum

/-! Two magnetic rows may be chosen on different annuli. Enlarging the
label interval preserves their vectors, so the common-annulus continuity
also controls the inverse on a neighborhood of the reference law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template.Gram

open Critical Filter MeasureTheory NonGaussian
open Equator.Law (dimension)
open Equator.Rigid (Measured)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Uniqueness.Rank.Radial.Projection (combine)
open Eliminate (Label pointVector realize)
open scoped Ring Topology

variable {Q : FieldLaw 2} {Δ a b a' b' : ℝ} {W : Submodule ℝ (space Q Δ)}
    [FiniteDimensional ℝ W] {κ : Type} [Fintype κ]

private def widen (ha : a' ≤ a) (hb : b ≤ b') (v : Label a b) : Label a' b' :=
  ⟨v.val, fun i => ⟨ha.trans_lt (v.property i).1, (v.property i).2.trans_le hb⟩⟩

private theorem widen_injective (ha : a' ≤ a) (hb : b ≤ b') :
    Function.Injective (widen ha hb) :=
  fun _ _ h => Subtype.ext (congrArg (fun v : Label a' b' => v.val) h)

omit [FiniteDimensional ℝ W] in
private theorem realize_widen (e : OrthonormalBasis κ ℝ W)
    (ha : a' ≤ a) (hb : b ≤ b') (c : κ → Label a b →₀ ℝ)
    (P : FieldLaw 2) (d : ℝ) :
    realize e (fun i => (c i).mapDomain (widen ha hb)) P d = realize e c P d := by
  simp only [realize, combine, Finsupp.sum_mapDomain_index_inj (widen_injective ha hb),
    pointVector, widen]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (e : OrthonormalBasis κ ℝ W)
    (c : κ → Label a b →₀ ℝ) (d : κ → Label a' b' →₀ ℝ)

include hν hS hp hw

/-- Operator norm continuity when the two rows have independently chosen
radial support intervals. -/
theorem pair :
    Continuous (fun x : ↥(clusterLaws ν S p) =>
      (realize e d x.val (dimension p x.val)).adjoint.comp
        (realize e c x.val (dimension p x.val))) := by
  let c' (i : κ) := (c i).mapDomain (widen (min_le_left a a') (le_max_left b b'))
  let d' (i : κ) := (d i).mapDomain (widen (min_le_right a a') (le_max_right b b'))
  refine (Gram.continuous hν hS hp hw e c' d').congr fun x => ?_
  dsimp only [c', d']
  rw [realize_widen, realize_widen]

/-- The inverse remains uniformly bounded near a law where the cross
Gram operator lies within one quarter of the identity. -/
theorem invert (x : ↥(clusterLaws ν S p)) :
    let C := fun y : ↥(clusterLaws ν S p) =>
      (realize e d y.val (dimension p y.val)).adjoint.comp
        (realize e c y.val (dimension p y.val))
    ‖C x - 1‖ ≤ 1/4 → ∀ᶠ y in 𝓝 x, IsUnit (C y) ∧ ‖(C y)⁻¹ʳ‖ ≤ 2 := by
  intro C hx
  have hc : Continuous C := pair hν hS hp hw e c d
  have h : C x ∈ Metric.ball (1 : W →L[ℝ] W) (1/2) := by
    rw [Metric.mem_ball, dist_eq_norm_sub (C x) (1 : W →L[ℝ] W)]
    exact hx.trans_lt (by norm_num)
  filter_upwards [(hc.continuousAt (x := x)).eventually_mem (Metric.isOpen_ball.mem_nhds h)] with y hy
  rw [Metric.mem_ball, dist_eq_norm_sub (C y) (1 : W →L[ℝ] W)] at hy
  exact Eliminate.invert hy.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template.Gram
end
