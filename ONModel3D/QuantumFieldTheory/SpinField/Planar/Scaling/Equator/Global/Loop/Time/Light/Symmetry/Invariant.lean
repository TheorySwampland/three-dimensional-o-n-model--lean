module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Hull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Total
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-! # A nonzero compact operator on each invariant summand -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped InnerProductSpace


open Set InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem in_hull {K : Set H} {S : Set (H →L[ℂ] H)} (hs : IsClosed S)
    (hc : Convex ℝ S) (h : ∀ x ∈ K, rankOne ℂ x x ∈ S) : hull K ⊆ S :=
  closure_minimal (convexHull_min (image_subset_iff.mpr h) hc) hs

private theorem compact_of_hull [CompleteSpace H] {K : Set H} {A : H →L[ℂ] H} (h : A ∈ hull K) :
    IsCompactOperator A := by
  refine in_hull (S := {T | IsCompactOperator T}) isClosed_setOfPred_isCompactOperator ?_ ?_ h
  · intro B hB C hC a b _ _ _
    exact (IsCompactOperator.smul hB a).add (IsCompactOperator.smul hC b)
  · intro x _
    change IsCompactOperator (rankOne ℂ x x)
    rw [rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton ℂ x)).comp_clm (innerSL ℂ x)

private theorem symmetric_of_hull [CompleteSpace H] {K : Set H} {A : H →L[ℂ] H} (h : A ∈ hull K) :
    A.IsSymmetric := by
  apply IsSelfAdjoint.isSymmetric
  refine in_hull (S := {T | star T = T}) (isClosed_eq continuous_star continuous_id) ?_ ?_ h
  · intro B hB C hC a b _ _ _
    change star (a • B + b • C) = _
    rw [star_add,star_smul,star_smul,star_trivial a,star_trivial b,
      show star B = B from hB, show star C = C from hC]
  · intro x _
    exact adjoint_rankOne x x

private theorem range_of_hull {E : Submodule ℂ H} (he : IsClosed (E : Set H))
    {K : Set H} (he' : K ⊆ E) {A : H →L[ℂ] H} (h : A ∈ hull K) (v : H) :
    A v ∈ E := by
  let ev := (ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ
  refine in_hull (S := ev ⁻¹' E) (he.preimage ev.continuous) ?_ ?_ h
  · exact ((E.restrictScalars ℝ).convex).linear_preimage ev.toLinearMap
  · intro x hx
    exact E.smul_mem _ (he' hx)

private def action (u : Motion H) : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
  u.toContinuousLinearEquiv.conjContinuousAlgEquiv.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

private theorem action_apply (u : Motion H) (A : H →L[ℂ] H) (x : H) :
    action u A x = u (A (u.symm x)) := rfl

private theorem action_rank (u : Motion H) (x : H) :
    action u (rankOne ℂ x x) = rankOne ℂ (u x) (u x) := by
  ext y
  rw [action_apply,rankOne_apply,rankOne_apply,map_smul]
  have h := u.inner_map_map x (u.symm y)
  rw [u.apply_symm_apply] at h
  rw [h]

private theorem preserves {K : Set H} (u : Motion H) (h : MapsTo u K K) :
    MapsTo (action u) (hull K) (hull K) := by
  refine in_hull (S := action u ⁻¹' hull K)
    (isClosed_closure.preimage (action u).continuous)
    ((convex_hull K).linear_preimage (action u).toLinearMap) ?_
  intro x hx
  rw [mem_preimage,action_rank]
  exact rank_mem (h hx)

/-- A compact invariant set not containing zero supplies a nonzero
compact symmetric operator that commutes with all the motions. -/
theorem invariant_operator [CompleteSpace H] (D : Subgroup (Motion H)) (hd : ∀ u v : D, Commute u.val v.val)
    {K : Set H} (hk : IsCompact K) (hn : K.Nonempty) (hz : (0 : H) ∉ K)
    (hi : ∀ u : D, MapsTo u.val K K)
    {E : Submodule ℂ H} (he : IsClosed (E : Set H)) (hs : K ⊆ E) :
    ∃ A : H →L[ℂ] H, IsCompactOperator A ∧ A.IsSymmetric ∧ A ≠ 0 ∧
      (∀ x, A x ∈ E) ∧ ∀ u : D, ∀ x, u.val (A x) = A (u.val x) := by
  have hh : (hull K).Nonempty := ⟨_, rank_mem hn.choose_spec⟩
  have hm (u v : D) (A : H →L[ℂ] H) :
      action u.val (action v.val A) = action v.val (action u.val A) := by
    change action (u.val * v.val) A = action (v.val * u.val) A
    rw [(hd u v).eq]
  obtain ⟨A,hA,hfix⟩ := fixed_on (compact_hull hk) (convex_hull K) hh
    (fun u : D => action u.val) (fun u => preserves u.val (hi u)) hm
  refine ⟨A,compact_of_hull hA,symmetric_of_hull hA,?_,range_of_hull he hs hA,?_⟩
  · exact fun h => zero_notMem_hull hk hn hz (h ▸ hA)
  · intro u x
    have h := DFunLike.congr_fun (hfix u) (u.val x)
    rwa [action_apply,LinearIsometryEquiv.symm_apply_apply] at h

/-- Commuting motions with precompact vector orbits have total joint
eigenvectors. The invariant compact operator is built in the operator
norm topology, directly in the closed convex hull of rank-one maps. -/
theorem dense_eig [CompleteSpace H] (D : Subgroup (Motion H)) (hd : ∀ u v : D, Commute u.val v.val)
    (hc : ∀ x, IsCompact (closure (Set.range fun u : D => u.val x))) :
    Dense (Submodule.span ℂ (eig D) : Set H) := by
  refine total_of_invariant D hd ?_
  intro E hn he hi
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hz : closure (Set.range fun u : D => u.val x) ⊆ {y | ‖y‖ = ‖x‖} := by
    refine closure_minimal ?_ (isClosed_eq continuous_norm continuous_const)
    rintro _ ⟨u,rfl⟩
    exact u.val.norm_map x
  refine invariant_operator D hd (hc x) ⟨x,subset_closure ⟨1,rfl⟩⟩ ?_ ?_ he ?_
  · intro h
    exact hx' (norm_eq_zero.mp ((show ‖(0 : H)‖ = ‖x‖ from hz h).symm.trans norm_zero))
  · intro u
    apply MapsTo.closure _ u.val.continuous
    rintro _ ⟨v,rfl⟩
    exact ⟨u*v,rfl⟩
  · exact closure_minimal (Set.range_subset_iff.mpr fun u => hi u x hx) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
