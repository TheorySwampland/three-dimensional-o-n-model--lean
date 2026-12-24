module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Orthogonal

/-! The conditional drift has dense range among the centred visible
readings, center-kernel/projection.md, lines 160–200. The conditional
expectation is written as a quotient of two averages over hidden angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open Filter MeasureTheory MvPolynomial LeeYang PhaseDiagram
open scoped InnerProductSpace Topology

variable {I : Type} [Fintype I] {N : ℕ+} {a b : Fin N}

instance (hab : a ≠ b) : (invariant (I := I) hab).HasOrthogonalProjection :=
  inferInstanceAs (Submodule.HasOrthogonalProjection (Submodule.span ℝ
    (Set.range fun F : C(I → Spin N, ℝ) => lift F - lift (averageC hab F)))ᗮ)

theorem averageC_pos (hab : a ≠ b) (S : Poly I N) (σ : I → Spin N) :
    0 < averageC hab (weight S) σ := by
  have hp : Continuous fun x : I → Circle => Plane.place hab σ x :=
    Continuous.comp (g := fun p : (I → Spin N) × (I → Circle) => Plane.place hab p.1 p.2)
      (f := fun x => (σ, x)) (Plane.continuous_place hab) (Continuous.prodMk_right σ)
  have hc : Continuous fun x => Real.exp (ev S (Plane.place hab σ x)) :=
    ((continuous_ev S).comp hp).rexp
  exact integral_exp_pos (hc.integrable_of_hasCompactSupport (.of_compactSpace _))

/-- The reciprocal of the averaged weight. -/
def reciprocal (hab : a ≠ b) (S : Poly I N) : C(I → Spin N, ℝ) :=
  ⟨fun σ => (averageC hab (weight S) σ)⁻¹,
    (averageC hab (weight S)).continuous.inv₀ fun σ => (averageC_pos hab S σ).ne'⟩

theorem visible_reciprocal (hab : a ≠ b) (S : Poly I N) :
    Plane.Visible hab (reciprocal hab S) := fun σ x =>
  congrArg (·⁻¹) (visible_average hab (weight S) σ x)

/-- The conditional expectation given the visible coordinates. -/
def condition (hab : a ≠ b) (S : Poly I N) (F : C(I → Spin N, ℝ)) : C(I → Spin N, ℝ) :=
  reciprocal hab S * averageC hab (F * weight S)

theorem visible_condition (hab : a ≠ b) (S : Poly I N) (F : C(I → Spin N, ℝ)) :
    Plane.Visible hab (condition hab S F) := fun σ x =>
  congrArg₂ (· * ·) (visible_reciprocal hab S σ x) (visible_average hab (F * weight S) σ x)

theorem averageC_add (hab : a ≠ b) (F G : C(I → Spin N, ℝ)) :
    averageC hab (F + G) = averageC hab F + averageC hab G := by
  have h (F : C(I → Spin N, ℝ)) (σ : I → Spin N) :
      Integrable (fun x => F (Plane.place hab σ x)) (XY.product I) :=
    (F.continuous.comp ((Plane.continuous_place hab).comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact ContinuousMap.ext fun σ => integral_add (h F σ) (h G σ)

theorem averageC_smul (hab : a ≠ b) (c : ℝ) (F : C(I → Spin N, ℝ)) :
    averageC hab (c • F) = c • averageC hab F :=
  ContinuousMap.ext fun σ => integral_const_mul c fun x => F (Plane.place hab σ x)

/-- Conditioning as a linear map. -/
def conditionL (hab : a ≠ b) (S : Poly I N) : C(I → Spin N, ℝ) →ₗ[ℝ] C(I → Spin N, ℝ) where
  toFun := condition hab S
  map_add' F G := by rw [condition, add_mul, averageC_add, mul_add, condition, condition]
  map_smul' c F := by
    rw [condition, smul_mul_assoc, averageC_smul, mul_smul_comm, condition, RingHom.id_apply]

theorem averageC_mul (hab : a ≠ b) {G : C(I → Spin N, ℝ)} (hG : Plane.Visible hab G)
    (F : C(I → Spin N, ℝ)) : averageC hab (G * F) = G * averageC hab F :=
  ContinuousMap.ext fun σ => average_mul hab hG σ

theorem reciprocal_mul (hab : a ≠ b) (S : Poly I N) :
    reciprocal hab S * averageC hab (weight S) = 1 :=
  ContinuousMap.ext fun σ => inv_mul_cancel₀ (averageC_pos hab S σ).ne'

/-- Conditioning inside the weighted integral. -/
theorem integral_condition (hab : a ≠ b) (S : Poly I N) {G : C(I → Spin N, ℝ)}
    (hG : Plane.Visible hab G) (F : C(I → Spin N, ℝ)) :
    ∫ σ, G σ * condition hab S F σ * Real.exp (ev S σ) ∂prior I N =
      ∫ σ, G σ * F σ * Real.exp (ev S σ) ∂prior I N := by
  have h1 := integral_average hab (G * condition hab S F * weight S).continuous
  have h2 := integral_average hab (G * F * weight S).continuous
  refine h1.symm.trans (Eq.trans ?_ h2)
  have hv : Plane.Visible hab (G * condition hab S F) := fun σ x =>
    congrArg₂ (· * ·) (hG σ x) (visible_condition hab S F σ x)
  have he : averageC hab (G * condition hab S F * weight S) = averageC hab (G * F * weight S) := by
    rw [averageC_mul hab hv, mul_assoc G F, averageC_mul hab hG, condition]
    calc G * (reciprocal hab S * averageC hab (F * weight S)) * averageC hab (weight S)
        = G * averageC hab (F * weight S) * (reciprocal hab S * averageC hab (weight S)) := by ring
      _ = _ := by rw [reciprocal_mul, mul_one]
  exact integral_congr_ae (ae_of_all _ fun σ => DFunLike.congr_fun he σ)

variable [DecidableEq I]

def driftL (a b : Fin N) (S : Poly I N) : Poly I N →ₗ[ℝ] Poly I N where
  toFun := drift a b S
  map_add' p q := by
    simp only [drift, map_add, add_mul]
    rw [← neg_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  map_smul' c p := by
    simp only [drift, Derivation.map_smul, smul_mul_assoc, ← smul_add, ← Finset.smul_sum, smul_neg,
      RingHom.id_apply]

/-- The conditional drift of a visible polynomial. -/
def flux (hab : a ≠ b) (S ψ : Poly I N) : C(I → Spin N, ℝ) :=
  condition hab S (evC (drift a b S ψ))

def fluxL (hab : a ≠ b) (S : Poly I N) : Poly I N →ₗ[ℝ] Space I N :=
  lift.toLinearMap.comp ((conditionL hab S).comp (evC.toLinearMap.comp (driftL a b S)))

theorem mem_closure_flux (hab : a ≠ b) {S : Poly I N} (hS : Coercive a b S) {F : Poly I N}
    (hF : F ∈ visible I a b) (h0 : ∫ σ, ev F σ * Real.exp (ev S σ) ∂prior I N = 0) :
    read F ∈ ((Subalgebra.toSubmodule (visible I a b)).map (fluxL hab S)).topologicalClosure := by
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
      ⟪y, lift (evC (drift a b S ψ) * weight S)⟫_ℝ = 0 := by
    have hc : averageC hab (reciprocal hab S * (evC (drift a b S ψ) * weight S)) =
        flux hab S ψ := averageC_mul hab (visible_reciprocal hab S) _
    rw [he, mem_invariant.mp hv, hc,
      hvi (z := lift (flux hab S ψ)) (lift_mem hab (visible_condition hab S _)), real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hu _ ⟨ψ, hψ, rfl⟩
  let c := ⟪y, read (1 : Poly I N)⟫_ℝ
  have hc : y = c • read (1 : Poly I N) := by
    refine sub_eq_zero.mp (eq_zero_of_inner_read fun p => ?_)
    rw [inner_sub_left, real_inner_smul_left, constant_of_orthogonal hab hS hy hd p, inner_read]
    simp only [ev_one, one_mul, c, sub_self]
  have h1 : reciprocal hab S * (averageC hab (weight S) * evC F) = evC F := by
    rw [← mul_assoc, reciprocal_mul, one_mul]
  calc ⟪u, read F⟫_ℝ = ⟪v, read F⟫_ℝ := (hvi (read_invariant hab hF)).symm
    _ = ⟪y, lift (averageC hab (weight S) * evC F)⟫_ℝ := by rw [he, h1, read_apply]
    _ = c * ∫ σ, ev F σ * Real.exp (ev S σ) ∂prior I N := by
      rw [hc, real_inner_smul_left, read_apply, inner_lift]
      congr 1
      refine Eq.trans ?_ (integral_mul_average hab (visible_ev hab hF) (continuous_ev F)
        (weight S).continuous)
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      change ev 1 σ * (average hab (weight S) σ * ev F σ) = _
      rw [ev_one, one_mul, mul_comm]
      rfl
    _ = 0 := by rw [h0, mul_zero]

/-- Approximation of a centred visible polynomial by conditional drifts. -/
theorem exists_flux (hab : a ≠ b) {S : Poly I N} (hS : Coercive a b S) {F : Poly I N}
    (hF : F ∈ visible I a b) (h0 : ∫ σ, ev F σ * Real.exp (ev S σ) ∂prior I N = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ ψ ∈ visible I a b, ‖lift (evC F - flux hab S ψ)‖ < ε := by
  obtain ⟨z, ⟨ψ, hψ, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp (mem_closure_flux hab hS hF h0) ε hε
  refine ⟨ψ, hψ, ?_⟩
  rw [map_sub]
  rwa [dist_eq_norm] at hz

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
