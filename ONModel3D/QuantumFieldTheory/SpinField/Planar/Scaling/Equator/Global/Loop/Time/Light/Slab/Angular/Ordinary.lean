module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ordinary.Open
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Path
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Scale

/-! # Periodic transfer paths with an unmarked interval -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular.Mark

open Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

private theorem trace_pow_mul_norm_le {J : Type*} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℂ} (hA : A.PosSemidef) (r : ℕ) (X : Matrix J J ℂ) :
    ‖Matrix.trace (A^r * X)‖ ≤ (A^r).trace.re * ‖X‖ := by
  let E := EuclideanSpace ℂ J
  let T := toEuclideanCLM (n := J) (𝕜 := ℂ)
  let B := T A
  let Y := T X
  have hp : B.IsPositive := by
    rw [← ContinuousLinearMap.isPositive_toLinearMap_iff, coe_toEuclideanCLM_eq_toEuclideanLin,
      isPositive_toEuclideanLin_iff]
    exact hA
  let e := hp.toLinearMap.isSymmetric.eigenvectorBasis rfl
  let a := hp.toLinearMap.isSymmetric.eigenvalues rfl
  have htrace (Z : E →L[ℂ] E) :
      LinearMap.trace ℂ E Z.toLinearMap = ∑ j, e.repr (Z (e j)) j := by
    rw [LinearMap.trace_eq_matrix_trace ℂ e.toBasis]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, e.coe_toBasis,
      e.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe]
  rw [← trace_euclidean (A^r * X), map_mul, map_pow, htrace, ← trace_euclidean (A^r), map_pow]
  change ‖∑ j, e.repr ((B^r * Y) (e j)) j‖ ≤
    (LinearMap.trace ℂ E (B^r).toLinearMap).re * ‖Y‖
  rw [trace_pow_re B hp, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  change ‖e.repr ((B^r) (Y (e j))) j‖ ≤ a j ^ r * ‖Y‖
  rw [pow_coord B hp, norm_mul, norm_pow]
  have haj : 0 ≤ a j := hp.toLinearMap.nonneg_eigenvalues rfl j
  rw [Complex.norm_of_nonneg haj]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg haj r)
  calc
    ‖e.repr (Y (e j)) j‖ ≤ ‖e j‖ * ‖Y (e j)‖ := by
      rw [e.repr_apply_apply]
      exact norm_inner_le_norm _ _
    _ ≤ ‖Y‖ := by simpa only [e.norm_eq_one, one_mul, mul_one] using Y.le_opNorm (e j)

/-- A time interval free of marks contributes its positive trace power, while
the remaining steps are bounded by the unmarked transfer norm per step. -/
theorem trace_bound {n : ℕ} {b d : ℕ+} {I : Type*}
    (S : Finset I) (M : I → Mark n b d) (L : ℕ+) (p : I → ZMod L.val)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → p i = p j →
      Disjoint (M i).support (periodNeighbourhood (M j).support)) {r : ℕ}
    (_hr : 0 < r) (hrL : r ≤ L.val)
    (hgap : ∃ a : ZMod L.val, ∀ i ∈ S, ∀ t : ℕ, t < r → p i ≠ a+t) :
    ‖∑ x : ZMod L.val → Flat.Layer n b d,
      (∏ t, Flat.layer n b d (x t) (x (t+1))) *
        ∏ i ∈ S, (M i).read (x (p i)) (x (p i+1))‖ ≤
      ‖Flat.layer n b d‖^(L.val-r) * ((Flat.layer n b d)^r).trace.re := by
  let K := Flat.layer n b d
  let B := edge S M p
  obtain ⟨a, ha⟩ := hgap
  have htrace : (∑ x : ZMod L.val → Flat.Layer n b d,
      (∏ t, K (x t) (x (t+1))) * ∏ i ∈ S, (M i).read (x (p i)) (x (p i+1))) =
        (Cycle.word B).trace := by
    rw [Cycle.trace_word]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [prod_read_edge S M p x (fun j => x (j+1)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact mul_div_cancel₀ _ (layer_entry_ne_zero (x j) (x (j+1)))
  have hgap' : Cycle.segment B a r = K^r := by
    exact Cycle.segment_eq_pow B a r K fun t ht => edge_empty S M p (a+t) fun i hi => ha i hi t ht
  let V := Cycle.segment B (a+(r : ZMod L.val)) (L.val-r)
  have hseg : Cycle.segment B a L.val = K^r * V := by
    calc
      _ = Cycle.segment B a (r+(L.val-r)) :=
        congrArg (Cycle.segment B a) (Nat.add_sub_of_le hrL).symm
      _ = _ := by rw [Cycle.segment_add, hgap']
  have hV : ‖V‖ ≤ ‖K‖^(L.val-r) :=
    norm_ofFn_prod_le _ _ (fun j => edge_norm S M p _ hsep)
  change ‖_‖ ≤ ‖K‖^(L.val-r) * (K^r).trace.re
  rw [htrace, ← Cycle.trace_segment B a, hseg, mul_comm (‖K‖^(L.val-r))]
  exact (trace_pow_mul_norm_le (Flat.layer_pos n b d) r V).trans
    (mul_le_mul_of_nonneg_left hV (Spectrum.trace_pow_nonneg (Flat.layer_pos n b d) r))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular.Mark
end
