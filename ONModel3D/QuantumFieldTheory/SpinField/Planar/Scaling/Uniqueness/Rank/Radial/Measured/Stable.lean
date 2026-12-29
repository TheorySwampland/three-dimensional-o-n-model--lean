module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Band.Open
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Bound

/-! One fixed table gives coordinates on the exact level in nearby
fibers. The coefficient estimate is uniform even when the Hilbert
spaces and the bases of the other energy levels vary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Regular

open Submodule Set Module Filter
open Selection.Threshold Selection.Threshold.Transport
open scoped Topology InnerProductSpace

variable {X I : Type*} [TopologicalSpace X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    {T : ∀ x, E x →L[ℝ] E x} {C : ∀ x, Submodule ℝ (E x)} {u : ∀ x, I → E x}
    {L : ℝ} {x : X}
    [∀ y, FiniteDimensional ℝ (Projection.endpoint (T y) (C y) L)]
    (g : Regular T C L x) (h : Family T C u)

include g h

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ε : ℝ}
    {b : OrthonormalBasis κ ℝ (Projection.endpoint (T x) (C x) L)}
    (t : Table (u x) (Projection.endpoint (T x) (C x) L) b ε)

theorem stable :
    ∀ᶠ y in 𝓝 x, Stable (Projection.endpoint (T y) (C y) L) (u y) t.row ε := by
  let W := fun y => Projection.endpoint (T y) (C y) L
  let G := fun y => Matrix.gram ℝ (columns (W y) (u y) t.row)
  have hG : Tendsto G (𝓝 x) (𝓝 (G x)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      (g.pair h (t.row i) (t.row j)).tendsto
  have he : G x = 1 := Matrix.gram_eq_one_iff_orthonormal.mpr (by
    rw [show columns (W x) (u x) t.row = b from funext t.projection]
    exact b.orthonormal)
  have hc : Continuous (fun A : Matrix κ κ ℝ => A.det) := continuous_id.matrix_det
  have hd : ∀ᶠ y in 𝓝 x, 1/2 < (G y).det :=
    ((hc.tendsto _).comp hG).eventually_const_lt (by norm_num [he])
  have ht : ∀ᶠ y in 𝓝 x, ∀ i, ‖combine (u y) (t.row i) -
      (W y).starProjection (combine (u y) (t.row i))‖ < ε := by
    refine eventually_all.mpr fun i => (g.tail h (t.row i)).eventually (gt_mem_nhds ?_)
    change ‖combine (u x) (t.row i) - ((W x).orthogonalProjectionOnto
      (combine (u x) (t.row i))).val‖ < ε
    rw [t.projection]
    exact t.close i
  filter_upwards [hd,ht,g.endpoint] with y hy he' hr
  refine ⟨hy,?_,he'⟩
  exact (Matrix.linearIndependent_of_det_gram_ne_zero
    (lt_trans (by norm_num : (0:ℝ) < 1/2) hy).ne').span_eq_top_of_card_eq_finrank'
      ((finrank_eq_card_basis b.toBasis).symm.trans hr.symm)

omit [DecidableEq κ] in
theorem coefficients :
    ∀ᶠ y in 𝓝 x, ∀ c : κ → ℝ, ‖c‖ ≤ 2 * ‖Fintype.linearCombination ℝ
      (columns (Projection.endpoint (T y) (C y) L) (u y) t.row) c‖ := by
  let s := {y | Nonempty (Regular T C L y)}
  let B := fun y => columns (Projection.endpoint (T y) (C y) L) (u y) t.row
  have hs : s ∈ 𝓝 x := g.nearby
  have hc (i j : κ) : ContinuousOn (fun y => ⟪B y i,B y j⟫_ℝ) s := by
    rintro y ⟨k⟩
    exact (k.pair h (t.row i) (t.row j)).continuousWithinAt
  have hb : Orthonormal ℝ (B x) := by
    rw [show B x = b from funext t.projection]
    exact b.orthonormal
  rw [← nhdsWithin_eq_nhds.mpr hs,nhdsWithin_eq_map_subtypeVal (mem_of_mem_nhds hs),eventually_map]
  exact coefficient_bound (p := (⟨x,mem_of_mem_nhds hs⟩ : s))
    (b := fun y : s => B y.val) (fun i j => (hc i j).domRestrict) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Regular
end
