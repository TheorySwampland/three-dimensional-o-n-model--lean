module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Physical.Sector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Transport

/-!
# Reconstruct the magnetic inclusion from three heat moments

The first moment tests the component of the physical heat step in
the image. The second fixes its entire squared norm. Symmetry of both
heat steps then carries the adjoint of the inclusion back to the
cubic level, where separation rules out any orthogonal remainder.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Submodule Set Module.End
open Selection.Threshold
open scoped InnerProductSpace

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} {u : I → E} {P : Fiber}
    [CompleteSpace P.E] {v : I → P.E}

private theorem cubic_lift (J : E →ₗᵢ[ℝ] P.E) (hT : T.toLinearMap.IsSymmetric)
    (ht : ∀ z, P.heat (J z) = J (T z))
    (hm : ∀ z, J z ∈ P.magnetic ⊓ P.invariant) (hj : ∀ i, J (u i) = v i)
    (hd : Separates P.cubic v) :
    P.cubic ≤ (⊤ : Submodule ℝ E).map J.toLinearMap := by
  intro e he
  let a := ContinuousLinearMap.adjoint J.toContinuousLinearMap e
  have ha (z : E) : ⟪z,a⟫_ℝ = ⟪J z,e⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_right _ _ _
  have he' : P.heat e = Real.exp (-3) • e := mem_eigenspace_iff.mp he.2
  have h : T a = Real.exp (-3) • a := by
    apply ext_inner_left ℝ
    intro z
    change ⟪z,T.toLinearMap a⟫_ℝ = _
    rw [← hT,real_inner_smul_right,ha,ha,ContinuousLinearMap.coe_coe,← ht]
    change ⟪P.heat.toLinearMap (J z),e⟫_ℝ = _
    rw [P.symmetric,ContinuousLinearMap.coe_coe,he',real_inner_smul_right]
  have hjc : J a ∈ P.cubic := by
    refine ⟨hm a,mem_eigenspace_iff.mpr ?_⟩
    change P.heat (J a) = _
    rw [ht,h,map_smul]
  have hzero : e - J a = 0 := by
    refine hd _ (P.cubic.sub_mem he hjc) fun i => ?_
    rw [← hj,inner_sub_right,J.inner_map_map,ha,sub_self]
  exact ⟨a,mem_top, (sub_eq_zero.mp hzero).symm⟩

theorem Separates.realization (hu : Separates ⊤ u) (ht : T.toLinearMap.IsSymmetric)
    (hg : ∀ n : ℕ, n ≤ 2 → ∀ i j,
      ⟪(P.heat ^ n) (v i),v j⟫_ℝ = ⟪(T ^ n) (u i),u j⟫_ℝ)
    (hm : ∀ i, v i ∈ P.magnetic ⊓ P.invariant) (hd : Separates P.cubic v) :
    ∃ J : E →ₗᵢ[ℝ] P.E, (∀ i, J (u i) = v i) ∧
      (∀ z, P.heat (J z) = J (T z)) ∧ (∀ z, J z ∈ P.magnetic ⊓ P.invariant) ∧
      P.cubic ≤ (⊤ : Submodule ℝ E).map J.toLinearMap := by
  have h0 := hg 0 (by decide)
  have h1 := hg 1 (by decide)
  have h2 := hg 2 le_rfl
  simp only [pow_zero,pow_one,pow_two,one_apply_eq_self,
    mul_apply_eq_comp] at h0 h1 h2
  obtain ⟨J,hj⟩ := Thermal.Exclusion.Detection.Positive.Disk.transport u v
    (fun z hz => hu z mem_top fun i => (real_inner_comm z (u i)).trans (hz i)) h0
  have hgen (i : I) : P.heat (J (u i)) = J (T (u i)) := by
    have hp : ⟪P.heat (v i),P.heat (v i)⟫_ℝ = ⟪T (u i),T (u i)⟫_ℝ :=
      (P.symmetric (P.heat (v i)) (v i)).symm.trans
        ((h2 i i).trans (ht (T (u i)) (u i)))
    have hc : ⟪P.heat (v i),J (T (u i))⟫_ℝ = ⟪T (u i),T (u i)⟫_ℝ := by
      have htmem : T (u i) ∈ (span ℝ (range u)).topologicalClosure := by
        rw [hu.closed_span isClosed_univ (fun _ => mem_top)]
        exact mem_top
      have heq : Set.EqOn (fun z => ⟪P.heat (v i),J z⟫_ℝ) (fun z => ⟪T (u i),z⟫_ℝ)
          (range u) := by
        rintro _ ⟨j,rfl⟩
        simpa only [hj] using h1 i j
      exact ContinuousLinearMap.eqOn_closure_span
        (f := (innerSL ℝ (P.heat (v i))).comp J.toContinuousLinearMap)
        (g := innerSL ℝ (T (u i))) heq htmem
    rw [hj,← sub_eq_zero,← inner_self_eq_zero (𝕜 := ℝ),inner_sub_left,inner_sub_right,
      inner_sub_right,real_inner_comm (P.heat (v i)) (J (T (u i))),J.inner_map_map,hp,hc,
      sub_self]
  have hs := hu.closed_span isClosed_univ (fun _ => mem_top)
  have hstep : P.heat.comp J.toContinuousLinearMap = J.toContinuousLinearMap.comp T := by
    refine ContinuousLinearMap.ext_on (dense_iff_topologicalClosure_eq_top.mpr hs) ?_
    rintro _ ⟨i,rfl⟩
    exact hgen i
  have hT : ∀ z, P.heat (J z) = J (T z) := fun z =>
    DFunLike.congr_fun hstep z
  have hmem (z : E) : J z ∈ P.magnetic ⊓ P.invariant := by
    have hc : IsClosed (P.magnetic : Set P.E) := by
      rw [show (P.magnetic : Set P.E) = ⋂ χ, {w | P.project χ w = 0} from by
        ext w
        simp only [SetLike.mem_coe,P.mem_magnetic,mem_iInter,mem_ofPred_eq]]
      exact isClosed_iInter fun χ => isClosed_eq (P.project χ).continuous continuous_const
    have hle : (span ℝ (range u)).topologicalClosure ≤
        (P.magnetic ⊓ P.invariant).comap J.toLinearMap := by
      refine topologicalClosure_minimal _ (span_le.mpr ?_)
        ((hc.inter P.invariant_closed).preimage J.continuous)
      rintro _ ⟨i,rfl⟩
      change J (u i) ∈ P.magnetic ⊓ P.invariant
      rw [hj]
      exact hm i
    rw [hs] at hle
    exact hle mem_top
  exact ⟨J,hj,hT,hmem,cubic_lift J ht hT hmem hj hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
