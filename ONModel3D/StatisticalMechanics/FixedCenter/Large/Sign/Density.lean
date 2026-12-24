module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Vanish

/-! The conditional drift has dense range among the centred readings without
hidden signs, center-kernel/projection.md, lines 160–200, in the variant of
uniform-phase-diagram/center/sign.md, lines 112–121. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open Filter MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible outside mem_outside rot ev_mul ev_X ev_one ev_add ev_smul
  continuous_ev read inner_read integrable_ev evC evC_apply lift inner_lift Space read_apply
  eq_zero_of_inner_read weight_apply)
open scoped InnerProductSpace Topology

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a : Fin N} {S : Poly I N} {c : I → ℝ}
  {s : ℝ}

theorem averageC_pos (S : Poly I N) (σ : I → Spin N) : 0 < averageC a (Projection.weight S) σ :=
  average_pos fun _ => Real.exp_pos _

/-- The reciprocal of the averaged weight. -/
def reciprocal (a : Fin N) (S : Poly I N) : C(I → Spin N, ℝ) :=
  ⟨fun σ => (averageC a (Projection.weight S) σ)⁻¹,
    (averageC a (Projection.weight S)).continuous.inv₀ fun σ => (averageC_pos S σ).ne'⟩

theorem blind_reciprocal (S : Poly I N) : Blind a (reciprocal a S) := fun ε σ =>
  congrArg (·⁻¹) (blind_average (Projection.weight S) ε σ)

/-- The conditional expectation given the visible coordinates. -/
def condition (a : Fin N) (S : Poly I N) (F : C(I → Spin N, ℝ)) : C(I → Spin N, ℝ) :=
  reciprocal a S * averageC a (F * Projection.weight S)

theorem blind_condition (S : Poly I N) (F : C(I → Spin N, ℝ)) : Blind a (condition a S F) :=
  fun ε σ => congrArg₂ (· * ·) (blind_reciprocal S ε σ)
    (blind_average (F * Projection.weight S) ε σ)

theorem averageC_add (F G : C(I → Spin N, ℝ)) :
    averageC a (F + G) = averageC a F + averageC a G :=
  ContinuousMap.ext fun σ => average_add F G σ

theorem averageC_mul {G : C(I → Spin N, ℝ)} (hG : Blind a G) (F : C(I → Spin N, ℝ)) :
    averageC a (G * F) = G * averageC a F :=
  ContinuousMap.ext fun σ => average_mul hG σ

theorem averageC_smul (r : ℝ) (F : C(I → Spin N, ℝ)) : averageC a (r • F) = r • averageC a F :=
  ContinuousMap.ext fun σ => average_mul (G := fun _ => r) (fun _ _ => rfl) σ

/-- Conditioning as a linear map. -/
def conditionL (a : Fin N) (S : Poly I N) : C(I → Spin N, ℝ) →ₗ[ℝ] C(I → Spin N, ℝ) where
  toFun := condition a S
  map_add' F G := by rw [condition, add_mul, averageC_add, mul_add, condition, condition]
  map_smul' c F := by
    rw [condition, smul_mul_assoc, averageC_smul, mul_smul_comm, condition, RingHom.id_apply]

theorem reciprocal_mul (S : Poly I N) :
    reciprocal a S * averageC a (Projection.weight S) = 1 :=
  ContinuousMap.ext fun σ => inv_mul_cancel₀ (averageC_pos S σ).ne'

def driftL (a : Fin N) (c : I → ℝ) (S : Poly I N) : Poly I N →ₗ[ℝ] Poly I N where
  toFun := drift a c S
  map_add' p q := by
    simp only [drift, map_add, mul_add, add_mul]
    rw [← neg_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  map_smul' r p := by
    simp only [drift, Derivation.map_smul, mul_smul_comm, smul_mul_assoc, ← smul_add,
      ← Finset.smul_sum, smul_neg, RingHom.id_apply]

/-- The conditional drift of a visible polynomial. -/
def flux (a : Fin N) (c : I → ℝ) (S ψ : Poly I N) : C(I → Spin N, ℝ) :=
  condition a S (evC (drift a c S ψ))

def fluxL (a : Fin N) (c : I → ℝ) (S : Poly I N) : Poly I N →ₗ[ℝ] Space I N :=
  lift.toLinearMap.comp ((conditionL a S).comp (evC.toLinearMap.comp (driftL a c S)))

theorem mem_closure_flux {b : Fin N} (hab : a ≠ b) (hs : Steady a S s) (hS : Coercive a c S)
    {F : Poly I N} (hF : F ∈ visible I a a)
    (h0 : ∫ σ, ev F σ * Real.exp (ev S σ) ∂prior I N = 0) :
    read F ∈ ((Subalgebra.toSubmodule (visible I a a)).map (fluxL a c S)).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
  let v := (invariant I a).starProjection u
  have hv : v ∈ invariant I a := Submodule.starProjection_apply_mem _ _
  have hvi {z : Space I N} (hz : z ∈ invariant I a) : ⟪v, z⟫_ℝ = ⟪u, z⟫_ℝ := by
    have h := Submodule.starProjection_inner_eq_zero (K := invariant I a) u z hz
    rw [inner_sub_left, sub_eq_zero] at h
    exact h.symm
  obtain ⟨y, hy, he⟩ := exists_mul hv (blind_reciprocal S)
  have hd (ψ : Poly I N) (hψ : ψ ∈ visible I a a) :
      ⟪y, lift (evC (drift a c S ψ) * Projection.weight S)⟫_ℝ = 0 := by
    have hc : averageC a (reciprocal a S * (evC (drift a c S ψ) * Projection.weight S)) =
        flux a c S ψ := averageC_mul (blind_reciprocal S) _
    rw [he, mem_invariant.mp hv, hc,
      hvi (z := lift (flux a c S ψ)) (lift_mem (blind_condition S _)), real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hu _ ⟨ψ, hψ, rfl⟩
  let r := ⟪y, read (1 : Poly I N)⟫_ℝ
  have hc : y = r • read (1 : Poly I N) := by
    refine sub_eq_zero.mp (eq_zero_of_inner_read fun p => ?_)
    rw [inner_sub_left, real_inner_smul_left, constant_of_orthogonal hab hs hS hy hd p, inner_read]
    simp only [ev_one, one_mul, r, sub_self]
  have h1 : reciprocal a S * (averageC a (Projection.weight S) * evC F) = evC F := by
    rw [← mul_assoc, reciprocal_mul, one_mul]
  calc ⟪u, read F⟫_ℝ = ⟪v, read F⟫_ℝ := (hvi (read_invariant hF)).symm
    _ = ⟪y, lift (averageC a (Projection.weight S) * evC F)⟫_ℝ := by rw [he, h1, read_apply]
    _ = r * ∫ σ, ev F σ * Real.exp (ev S σ) ∂prior I N := by
      rw [hc, real_inner_smul_left, read_apply, inner_lift]
      congr 1
      refine Eq.trans ?_ (integral_mul_average (blind_ev hF) (continuous_ev F)
        (Projection.weight S).continuous)
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      change ev 1 σ * (average a (Projection.weight S) σ * ev F σ) = _
      rw [ev_one, one_mul, mul_comm]
      rfl
    _ = 0 := by rw [h0, mul_zero]

/-- Approximation of a centred visible polynomial by conditional drifts. -/
theorem exists_flux {b : Fin N} (hab : a ≠ b) (hs : Steady a S s) (hS : Coercive a c S)
    {F : Poly I N} (hF : F ∈ visible I a a)
    (h0 : ∫ σ, ev F σ * Real.exp (ev S σ) ∂prior I N = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ visible I a a, ‖lift (evC F - flux a c S ψ)‖ < ε := by
  obtain ⟨z, ⟨ψ, hψ, rfl⟩, hz⟩ :=
    Metric.mem_closure_iff.mp (mem_closure_flux hab hs hS hF h0) ε hε
  refine ⟨ψ, hψ, ?_⟩
  rw [map_sub]
  rwa [dist_eq_norm] at hz

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
