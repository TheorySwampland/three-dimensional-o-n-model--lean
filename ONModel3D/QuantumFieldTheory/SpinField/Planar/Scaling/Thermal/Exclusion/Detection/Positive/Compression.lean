module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Resolution

/-! The regularized projections may be chosen by testing only the
input vectors and the images under the original operator and its
adjoint. The clipped matrix entries give a single positive kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open InnerProductSpace (rankOne)
open ContinuousLinearMap (adjoint)
open FixedCenter.Large.Projection (lift)
open scoped InnerProductSpace

namespace Collar

variable {Ω E J : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype J] {μ : Measure Ω} (c : Collar μ E J) (Y : Fiberwise μ E)

def projection : Fiberwise μ E where
  op z := (c.bin z).compress
  measurable := by
    have hc : Continuous (fun t : J → E => ∑ i, rankOne ℝ (t i) (t i)) :=
      continuous_finsetSum _ fun i _ =>
        ((rankOne ℝ).continuous.comp (continuous_apply i)).clm_apply (continuous_apply i)
    exact hc.comp_aestronglyMeasurable c.measurable
  bound z := (c.bin z).norm_compress

theorem projected : (c.signed Y).operator =
    c.projection.operator.comp (Y.operator.comp c.projection.operator) := by
  refine ContinuousLinearMap.ext fun v => ?_
  apply Lp.ext
  filter_upwards [(c.signed Y).operator_ae v,
    c.projection.operator_ae (Y.operator (c.projection.operator v)),
    Y.operator_ae (c.projection.operator v),c.projection.operator_ae v] with z h₀ h₁ h₂ h₃
  change (c.signed Y).operator v z = c.projection.operator (Y.operator (c.projection.operator v)) z
  rw [h₀,h₁,h₂,h₃]
  rfl

variable [CompleteSpace E]

theorem self_adjoint : adjoint c.projection.operator = c.projection.operator := by
  rw [← Fiberwise.dual_operator]
  refine ContinuousLinearMap.ext fun v => ?_
  apply Lp.ext
  filter_upwards [c.projection.dual.operator_ae v,c.projection.operator_ae v] with z h g
  rw [h,g]
  change adjoint ((c.bin z).compress) (v z) = (c.bin z).compress (v z)
  simp only [Partition.compress,map_sum,InnerProductSpace.adjoint_rankOne]

private theorem short {H G : Type*} [NormedAddCommGroup H] [NormedAddCommGroup G]
    [NormedSpace ℝ H] [NormedSpace ℝ G] {A : H →L[ℝ] G} (h : ‖A‖ ≤ 1) (x y : H) :
    dist (A x) (A y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact (A.le_of_opNorm_le h _).trans_eq (one_mul _)

omit [CompleteSpace E] in
theorem step {B : Lp E 2 μ →L[ℝ] Lp E 2 μ} (hb : ‖B‖ ≤ 1) (v : Lp E 2 μ) :
    dist (c.projection.operator (B (c.projection.operator v))) (B v) ≤
      dist (c.projection.operator v) v + dist (c.projection.operator (B v)) (B v) :=
  (dist_triangle _ (c.projection.operator (B v)) _).trans (add_le_add
    ((short c.projection.norm_operator _ _).trans (short hb _ _)) le_rfl)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (U : H →ₗᵢ[ℝ] Lp E 2 μ)

theorem signed_error (x : H) :
    dist ((c.signed Y).pull U x) (Y.pull U x) ≤
      dist (c.projection.operator (U x)) (U x) +
        dist (c.projection.operator (Y.operator (U x))) (Y.operator (U x)) := by
  have h : ‖adjoint U.toContinuousLinearMap‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact Fiberwise.norm_isometry U
  rw [Fiberwise.pull,Fiberwise.pull,c.projected]
  exact (short h _ _).trans (c.step Y.norm_operator (U x))

theorem signed_dual_error (x : H) :
    dist (adjoint ((c.signed Y).pull U) x) (adjoint (Y.pull U) x) ≤
      dist (c.projection.operator (U x)) (U x) +
        dist (c.projection.operator (adjoint Y.operator (U x))) (adjoint Y.operator (U x)) := by
  rw [← Fiberwise.dual_pull,← Fiberwise.dual_pull]
  rw [Fiberwise.pull,Fiberwise.pull,Fiberwise.dual_operator,Fiberwise.dual_operator,
    c.projected,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,c.self_adjoint]
  have h : ‖adjoint U.toContinuousLinearMap‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact Fiberwise.norm_isometry U
  have hy : ‖adjoint Y.operator‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact Y.norm_operator
  exact (short h _ _).trans (c.step hy (U x))

/-- These are the finitely many vector tests needed for clamping on
both sides. The entry loss is paid only on the original inputs. -/
structure Ready (V : Finset H) (ε : ℝ) : Prop where
  input : ∀ x ∈ V, dist (c.projection.operator (U x)) (U x) ≤ ε
  image : ∀ x ∈ V,
    dist (c.projection.operator (Y.operator (U x))) (Y.operator (U x)) ≤ ε
  dual : ∀ x ∈ V,
    dist (c.projection.operator (adjoint Y.operator (U x))) (adjoint Y.operator (U x)) ≤ ε
  entry : ∀ x ∈ V, (∫ z, c.cost Y (U x) z ∂μ) ≤ ε^2

theorem replacement {ε : ℝ} (he : 0 ≤ ε) {V : Finset H} (hr : c.Ready Y U V ε)
    {x : H} (hx : x ∈ V) :
    dist ((c.corrected Y).pull U x) (Y.pull U x) ≤ 3 * ε ∧
      dist (adjoint ((c.corrected Y).pull U) x) (adjoint (Y.pull U) x) ≤ 3 * ε := by
  have h₁ := le_of_sq_le_sq ((c.error Y U x).trans (hr.entry x hx)) he
  have h₂ := le_of_sq_le_sq ((c.dual_error Y U x).trans (hr.entry x hx)) he
  rw [← dist_eq_norm] at h₁ h₂
  have heq : 3 * ε = ε + (ε + ε) := by ring
  rw [heq]
  exact ⟨(dist_triangle _ _ _).trans (add_le_add h₁
      ((c.signed_error Y U x).trans (add_le_add (hr.input x hx) (hr.image x hx)))),
    (dist_triangle _ _ _).trans (add_le_add h₂
      ((c.signed_dual_error Y U x).trans (add_le_add (hr.input x hx) (hr.dual x hx))))⟩

open Mixing (distance reflection)

/-- Simultaneous positive implementation at finite lattice resolution.
The two vector inequalities compare to the original operator. The
reflected pairings compare to its corrected matrix elements. -/
theorem approximate {h : ℕ} (hh : 1 ≤ h)
    (R : Square.Space h →ₗᵢ[ℝ] Lp E 2 μ)
    (hp : ∀ f : Test ↥(square h), (∀ x, 0 ≤ f x) →
      ∀ᵐ z ∂μ, ∀ i, 0 ≤ ⟪R (lift f) z,(c.bin z).cell i⟫_ℝ)
    {ε : ℝ} (he : 0 < ε) {V : Finset (Square.Space h)}
    (hr : c.Ready Y R V ε) (n : ℕ) :
    ∃ (K : Kernel ↥(square h)) (T : Square.Map h), FiniteRank K ∧
      Implements K T ∧ ‖T‖ ≤ 1 ∧ K.Bound 1 ∧
      (∀ v ∈ V, dist (T v) (Y.pull R v) < 4 * ε ∧
        dist (adjoint T v) (adjoint (Y.pull R) v) < 4 * ε) ∧
      ∀ k ≤ n, dist (reflection (read h K) (read h K) (distance (2*h) k))
        (reflection (Square.wall ((c.corrected Y).pull R))
          (Square.wall ((c.corrected Y).pull R)) (distance (2*h) k)) < ε := by
  obtain ⟨K,T,hK,hT,hn,hb,hv,hk⟩ :=
    Square.finite (c.preserves Y R hp) hh V n he
  have hu := (c.corrected Y).norm_pull R
  refine ⟨K,T,hK,hT,hn.trans hu,?_,?_,hk⟩
  · intro f hf
    exact (hb f hf).trans (mul_le_mul_of_nonneg_right hu
      (integral_nonneg fun _ => mul_self_nonneg _))
  · intro v hv'
    obtain ⟨h₁,h₂⟩ := hv v hv'
    obtain ⟨h₃,h₄⟩ := c.replacement Y R he.le hr hv'
    have heq : ε + 3 * ε = 4 * ε := by ring
    exact ⟨(dist_triangle _ _ _).trans_lt ((add_lt_add_of_lt_of_le h₁ h₃).trans_eq heq),
      (dist_triangle _ _ _).trans_lt ((add_lt_add_of_lt_of_le h₂ h₄).trans_eq heq)⟩

end Collar
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
