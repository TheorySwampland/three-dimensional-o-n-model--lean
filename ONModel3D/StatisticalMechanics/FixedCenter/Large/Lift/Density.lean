module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Variance

/-! The conditional drifts are dense among all centred continuous readings
of the visible coordinates, not only among the polynomials,
uniform-phase-diagram/arm/lift.md, lines 53–54. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift

open Filter MeasureTheory MvPolynomial LeeYang PhaseDiagram Projection
open scoped InnerProductSpace Topology

variable {I : Type} [Fintype I] {N : ℕ+} {a b : Fin N} {S : Poly I N}
  {G : C(I → Spin N, ℝ)}

theorem mem_closure_flux [DecidableEq I] (hab : a ≠ b) (hS : Coercive a b S)
    (hG : Plane.Visible hab G) (h0 : mass S G = 0) :
    lift G ∈ ((Subalgebra.toSubmodule (visible I a b)).map (fluxL hab S)).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
  let v := (invariant hab).starProjection u
  have hv : v ∈ invariant hab := Submodule.starProjection_apply_mem _ _
  have hvi {z : Space I N} (hz : z ∈ invariant hab) : ⟪v, z⟫_ℝ = ⟪u, z⟫_ℝ := by
    have h := Submodule.starProjection_inner_eq_zero (K := invariant hab) u z hz
    rw [inner_sub_left, sub_eq_zero] at h
    exact h.symm
  obtain ⟨y, hy, he⟩ := exists_mul hab hv (visible_reciprocal hab S)
  have hd (ψ : Poly I N) (hψ : ψ ∈ visible I a b) :
      ⟪y, lift (evC (drift a b S ψ) * Projection.weight S)⟫_ℝ = 0 := by
    have hc : averageC hab (reciprocal hab S * (evC (drift a b S ψ) * Projection.weight S)) =
        flux hab S ψ := averageC_mul hab (visible_reciprocal hab S) _
    rw [he, mem_invariant.mp hv, hc,
      hvi (z := lift (flux hab S ψ)) (lift_mem hab (visible_condition hab S _)), real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hu _ ⟨ψ, hψ, rfl⟩
  let c := ⟪y, read (1 : Poly I N)⟫_ℝ
  have hc : y = c • read (1 : Poly I N) := by
    refine sub_eq_zero.mp (eq_zero_of_inner_read fun p => ?_)
    rw [inner_sub_left, real_inner_smul_left, constant_of_orthogonal hab hS hy hd p, inner_read]
    simp only [ev_one, one_mul, c, sub_self]
  have h1 : reciprocal hab S * (averageC hab (Projection.weight S) * G) = G := by
    rw [← mul_assoc, reciprocal_mul, one_mul]
  calc ⟪u, lift G⟫_ℝ = ⟪v, lift G⟫_ℝ := (hvi (lift_mem hab hG)).symm
    _ = ⟪y, lift (averageC hab (Projection.weight S) * G)⟫_ℝ := by rw [he, h1]
    _ = c * mass S G := by
      rw [hc, real_inner_smul_left, read_apply, inner_lift]
      congr 1
      refine Eq.trans ?_ (integral_mul_average hab hG G.continuous (Projection.weight S).continuous)
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      change ev 1 σ * (average hab (Projection.weight S) σ * G σ) = _
      rw [ev_one, one_mul, mul_comm]
      rfl
    _ = 0 := by rw [h0, mul_zero]

theorem half_bound (S : Poly I N) (F : C(I → Spin N, ℝ)) :
    ‖lift (half S * F)‖ ≤ ‖half S‖ * ‖lift F‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, norm_lift_sq, norm_lift_sq, ← integral_const_mul]
  refine integral_mono (((half S * F).continuous.pow 2).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (((F.continuous.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _) fun σ => ?_
  dsimp only
  rw [ContinuousMap.mul_apply, mul_pow, ← sq_abs (half S σ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    ((half S).norm_coe_le_norm σ) 2) (sq_nonneg _)

/-- The weighted square distance from a centred visible reading to the conditional
drifts is zero. -/
theorem exists_flux [DecidableEq I] (hab : a ≠ b) (hS : Coercive a b S)
    (hG : Plane.Visible hab G) (h0 : mass S G = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ visible I a b, mass S ((G - flux hab S ψ) ^ 2) < ε := by
  have hr : 0 < Real.sqrt ε / (‖half S‖ + 1) := by positivity
  obtain ⟨z, ⟨ψ, hψ, rfl⟩, hz⟩ :=
    Metric.mem_closure_iff.mp (mem_closure_flux hab hS hG h0) _ hr
  refine ⟨ψ, hψ, ?_⟩
  have hz' : ‖lift (G - flux hab S ψ)‖ < Real.sqrt ε / (‖half S‖ + 1) := by
    rw [map_sub]
    rwa [dist_eq_norm] at hz
  have h1 : ‖lift (half S * (G - flux hab S ψ))‖ < Real.sqrt ε := by
    refine (half_bound S _).trans_lt ?_
    rw [lt_div_iff₀ (by positivity)] at hz'
    refine lt_of_le_of_lt ?_ hz'
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only) (norm_nonneg _)
  rw [← norm_half_sq]
  calc _ < Real.sqrt ε ^ 2 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    _ = ε := Real.sq_sqrt hε.le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift
end
