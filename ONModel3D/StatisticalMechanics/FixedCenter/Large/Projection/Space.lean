module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Angle
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Constant
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Mean square readings of polynomials and their components of a given
degree, center-kernel/projection.md, lines 150–200. Readings which do not
feel the hidden angles form a closed subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {I : Type} [Fintype I] {N : ℕ+} {a b : Fin N}

abbrev Space (I : Type) [Fintype I] (N : ℕ+) := Lp ℝ 2 (prior I N)

def lift : C(I → Spin N, ℝ) →L[ℝ] Space I N := ContinuousMap.toLp 2 (prior I N) ℝ

theorem inner_lift (F G : C(I → Spin N, ℝ)) :
    ⟪lift F, lift G⟫_ℝ = ∫ σ, F σ * G σ ∂prior I N := by
  rw [lift, ContinuousMap.inner_toLp]
  exact integral_congr_ae (ae_of_all _ fun σ => mul_comm _ _)

theorem norm_lift_sq (F : C(I → Spin N, ℝ)) : ‖lift F‖ ^ 2 = ∫ σ, F σ ^ 2 ∂prior I N := by
  rw [← real_inner_self_eq_norm_sq, inner_lift]
  exact integral_congr_ae (ae_of_all _ fun σ => (sq _).symm)

/-- Evaluation as a homomorphism to continuous functions. -/
def evC : Poly I N →ₐ[ℝ] C(I → Spin N, ℝ) where
  toFun p := ⟨ev p, continuous_ev p⟩
  map_one' := ContinuousMap.ext ev_one
  map_mul' p q := ContinuousMap.ext (ev_mul p q)
  map_zero' := ContinuousMap.ext ev_zero
  map_add' p q := ContinuousMap.ext (ev_add p q)
  commutes' c := ContinuousMap.ext (ev_C c)

omit [Fintype I] in
@[simp] theorem evC_apply (p : Poly I N) (σ : I → Spin N) : evC p σ = ev p σ := rfl

def read : Poly I N →ₗ[ℝ] Space I N := lift.toLinearMap.comp evC.toLinearMap

theorem read_apply (p : Poly I N) : read p = lift (evC p) := rfl

theorem inner_read (p q : Poly I N) :
    ⟪read p, read q⟫_ℝ = ∫ σ, ev p σ * ev q σ ∂prior I N := inner_lift _ _

theorem norm_read_sq (p : Poly I N) : ‖read p‖ ^ 2 = ∫ σ, ev p σ ^ 2 ∂prior I N := norm_lift_sq _

theorem eq_zero_of_inner_read {y : Space I N} (h : ∀ p, ⟪y, read p⟫_ℝ = 0) : y = 0 := by
  have hs : (evC (I := I) (N := N)).range.topologicalClosure = ⊤ := by
    refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
    intro σ τ hn
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    have hk : ∃ k, (σ i).val k ≠ (τ i).val k := by
      by_contra h
      push Not at h
      exact hi (Subtype.ext (PiLp.ext h))
    obtain ⟨k, hk⟩ := hk
    refine ⟨_, ⟨evC (X (i, k)), ⟨X (i, k), rfl⟩, rfl⟩, ?_⟩
    simpa using hk
  have hd : Dense (Set.range (evC (I := I) (N := N))) := by
    intro F
    have hF : F ∈ (evC (I := I) (N := N)).range.topologicalClosure := hs ▸ Algebra.mem_top
    exact hF
  have hl : DenseRange (lift (I := I) (N := N)) :=
    ContinuousMap.toLp_denseRange ℝ (prior I N) ℝ (by norm_num)
  have hc : DenseRange (fun p : Poly I N => read p) :=
    hl.comp (f := evC) hd lift.continuous
  exact hc.eq_zero_of_inner_left ℝ h

def averageC (hab : a ≠ b) (F : C(I → Spin N, ℝ)) : C(I → Spin N, ℝ) :=
  ⟨average hab F, continuous_average hab F.continuous⟩

/-- The readings unchanged by averaging over the hidden angles. -/
def invariant (hab : a ≠ b) : Submodule ℝ (Space I N) :=
  (Submodule.span ℝ (Set.range fun F : C(I → Spin N, ℝ) => lift F - lift (averageC hab F)))ᗮ

theorem mem_invariant {hab : a ≠ b} {y : Space I N} :
    y ∈ invariant hab ↔ ∀ F, ⟪y, lift F⟫_ℝ = ⟪y, lift (averageC hab F)⟫_ℝ := by
  constructor
  · intro h F
    have := (Submodule.mem_orthogonal' _ _).mp h _ (Submodule.subset_span ⟨F, rfl⟩)
    rwa [inner_sub_right, sub_eq_zero] at this
  · intro h
    refine (Submodule.mem_orthogonal' _ _).mpr fun u hu => ?_
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, rfl⟩ := hx
      rw [inner_sub_right, h F, sub_self]
    | zero => exact inner_zero_right _
    | add x z _ _ hx hz => rw [inner_add_right, hx, hz, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

theorem lift_mem (hab : a ≠ b) {G : C(I → Spin N, ℝ)} (hG : Plane.Visible hab G) :
    lift G ∈ invariant hab := mem_invariant.mpr fun F => by
  rw [inner_lift, inner_lift]
  exact (integral_mul_average hab hG G.continuous F.continuous).symm

theorem visible_ev (hab : a ≠ b) {p : Poly I N} (hp : p ∈ visible I a b) :
    Plane.Visible hab (ev p) := by
  intro σ x
  let τ := Plane.place hab σ x
  let u (t : ℝ) (k : I × Fin N) := (σ k.1).val k.2 + t * ((τ k.1).val k.2 - (σ k.1).val k.2)
  have hd (t : ℝ) : HasDerivAt (fun r => eval (u r) p) 0 t := by
    have hk (k : I × Fin N) : HasDerivAt (fun r => u r k)
        ((τ k.1).val k.2 - (σ k.1).val k.2) t := by
      exact (((hasDerivAt_id' t).mul_const ((τ k.1).val k.2 - (σ k.1).val k.2)).const_add
        ((σ k.1).val k.2)).congr_deriv (one_mul _)
    refine (hasDerivAt_eval p hk).congr_deriv (Finset.sum_eq_zero fun k _ => ?_)
    obtain ⟨i, k⟩ := k
    by_cases ha : k = a
    · rw [ha, (hp i).1, map_zero, zero_mul]
    by_cases hb : k = b
    · rw [hb, (hp i).2, map_zero, zero_mul]
    · rw [show (τ i).val k = (σ i).val k from Plane.place_other hab σ x i k ha hb, sub_self,
        mul_zero]
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
    1 0
  have h1 : u 1 = fun k => (τ k.1).val k.2 := by
    funext k
    simp [u]
  have h0 : u 0 = fun k => (σ k.1).val k.2 := by
    funext k
    simp [u]
  rwa [h1, h0] at hc

/-- A visible continuous factor can be moved to the other side and keeps the
subspace. -/
theorem exists_mul (hab : a ≠ b) {y : Space I N} (hy : y ∈ invariant hab)
    {c : C(I → Spin N, ℝ)} (hc : Plane.Visible hab c) :
    ∃ z ∈ invariant hab, ∀ F, ⟪z, lift F⟫_ℝ = ⟪y, lift (c * F)⟫_ℝ := by
  have hm : MemLp (fun σ => c σ * y σ) 2 (prior I N) :=
    MemLp.of_le_mul (c := ‖c‖) (Lp.memLp y)
      (c.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable y))
      (ae_of_all _ fun σ => (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (c.norm_coe_le_norm σ) (norm_nonneg _)))
  let z : Space I N := MemLp.toLp _ hm
  have h (F : C(I → Spin N, ℝ)) : ⟪z, lift F⟫_ℝ = ⟪y, lift (c * F)⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hm, F.coeFn_toLp (p := 2) (𝕜 := ℝ) (prior I N),
      (c * F).coeFn_toLp (p := 2) (𝕜 := ℝ) (prior I N)] with σ h1 h2 h3
    change ⟪z σ, ContinuousMap.toLp 2 (prior I N) ℝ F σ⟫_ℝ =
      ⟪y σ, ContinuousMap.toLp 2 (prior I N) ℝ (c * F) σ⟫_ℝ
    rw [h1, h2, h3, ContinuousMap.mul_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  refine ⟨z, mem_invariant.mpr fun F => ?_, h⟩
  rw [h, h, mem_invariant.mp hy (c * F)]
  congr 2
  exact ContinuousMap.ext fun σ => average_mul hab hc σ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
