module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reduction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Graph comparison with a possibly nonstandard ambient space

At a parameter with no gain over the one-leg resolvent, perturb the
intrinsic optimizer inside the ambient real graph. The resulting normal
equations identify both real projections on the complex line generated
by the resolvent vector.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Axis

open UniqueCFT.Modular UniqueCFT.Modular.Logarithm ClosedSubmodule Complex Filter
open scoped InnerProductSpace ComplexConjugate

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S : StandardSubspace H} {L : ClosedSubmodule ℝ E} {V : H →ₗᵢ[ℂ] E}
    {x : H} {t : ℝ}

/-- The Tomita relation also allows a complex summand in the ambient
real space. It need not be the graph of an operator. -/
def Relation (L : ClosedSubmodule ℝ E) (u v : E) : Prop :=
  u + v ∈ L ∧ u - v ∈ L.mulI

theorem Relation.direction {y : E} (hy : y ∈ L) (c : ℂ) :
    Relation L (conj c • y) (c • y) := by
  rw [Relation, ← add_smul, ← sub_smul,
    show conj c + c = ((2 * c.re : ℝ) : ℂ) by apply Complex.ext <;> simp; ring,
    show conj c - c = I * ((-2 * c.im : ℝ) : ℂ) by apply Complex.ext <;> simp; ring,
    mul_smul, Complex.coe_smul, Complex.coe_smul]
  exact ⟨L.smul_mem _ hy, mulI_mem (L.smul_mem _ hy)⟩

theorem Relation.perturb {a b p q : E} (h : Relation L a b) (k : Relation L p q) (s : ℝ) :
    Relation L (a + s • p) (b + s • q) := by
  rw [Relation, add_add_add_comm, add_sub_add_comm, ← smul_add, ← smul_sub]
  exact ⟨L.add_mem h.1 (L.smul_mem _ k.1), L.mulI.add_mem h.2 (L.mulI.smul_mem _ k.2)⟩

omit [CompleteSpace H] in
theorem Relation.embed (hu : ∀ z ∈ S.toClosedSubmodule, V z ∈ L) {u v : H}
    (h : Graph S u v) : Relation L (V u) (V v) := by
  refine ⟨by rw [← map_add]; exact hu _ h.1, ?_⟩
  obtain ⟨z, hz, he⟩ := mem_mulI_iff.mp h.2
  rw [← map_sub, he, map_smul]
  exact mulI_mem (hu _ hz)

def trial (x : E) (t : ℝ) (a b : E) : ℝ :=
  2 * ⟪x, a⟫_ℝ - (t * ‖a‖ ^ 2 + ‖b‖ ^ 2)

/-- A scalar comparison of all ambient trials with the intrinsic reading. -/
def Saturated (V : H →ₗᵢ[ℂ] E) (S : StandardSubspace H) (L : ClosedSubmodule ℝ E)
    (x : H) (t : ℝ) : Prop :=
  ∀ a b, Relation L a b → trial (V x) t a b ≤ resValue S x t

private theorem stationarity {x a b p q : E}
    (h : ∀ s : ℝ, trial x t (a + s • p) (b + s • q) ≤ trial x t a b) :
    ⟪x - t • a, p⟫_ℝ = ⟪b, q⟫_ℝ := by
  have ha : HasDerivAt (fun s : ℝ => a + s • p) p 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const p).const_add a
  have hb : HasDerivAt (fun s : ℝ => b + s • q) q 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const q).const_add b
  have hd := (((hasDerivAt_const (0 : ℝ) x).inner ℝ ha).const_mul 2).sub
    ((ha.norm_sq.const_mul t).add hb.norm_sq)
  have hm : IsLocalMax (fun s : ℝ => trial x t (a + s • p) (b + s • q)) 0 := by
    exact Eventually.of_forall fun s => by simpa only [zero_smul, add_zero] using h s
  have he := hm.hasDerivAt_eq_zero hd
  simp only [inner_zero_left, zero_smul, add_zero] at he
  rw [inner_sub_left, real_inner_smul_left]
  linarith only [he]

theorem optimizer (V : H →ₗᵢ[ℂ] E) (S : StandardSubspace H) (x : H) (ht : 0 < t) :
    trial (V x) t (V (transform S (resolver S t x))) (V (flip S (resolver S t x))) =
      resValue S x t := by
  rw [trial, inner_real_eq_re_inner, V.inner_map_map, V.norm_map, V.norm_map,
    resolver_score S x ht _ _ (transform_graph S (resolver S t x))]
  simp

private theorem resolver_balance (S : StandardSubspace H) (x : H) (ht : 0 < t) :
    x - t • transform S (resolver S t x) = resolver S t x - transform S (resolver S t x) := by
  have hc := cfc_commute_cfc (fun s : ℝ => (1 - s + t * s)⁻¹) id (transform S)
  rw [cfc_id ℝ _ (transform_selfAdjoint S)] at hc
  have he : resolver S t (transform S x) = transform S (resolver S t x) :=
    DFunLike.congr_fun hc.eq x
  have hr := resolver_step S x ht
  rw [he, sub_smul, one_smul] at hr
  refine Eq.trans ?_ (congrArg (· - transform S (resolver S t x)) hr).symm
  abel

variable [CompleteSpace E]

theorem Saturated.projection (h : Saturated V S L x t) (ht : 0 < t)
    (hu : ∀ z ∈ S.toClosedSubmodule, V z ∈ L) (c : ℂ) :
    proj L (V (c • resolver S t x)) = V (proj S.toClosedSubmodule (c • resolver S t x)) := by
  let z := resolver S t x
  have hr := Relation.embed hu (transform_graph S z)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hu _ (UniqueCFT.Modular.proj_mem _ _))
  intro y hy
  have hd := Relation.direction (show y ∈ L from hy) c
  have hs := stationarity (t := t) (x := V x)
    (a := V (transform S z)) (b := V (flip S z)) (p := conj c • y) (q := c • y)
    (fun s => (h _ _ (hr.perturb hd s)).trans_eq (optimizer V S x ht).symm)
  have hv : V x - t • V (transform S z) = V (z - transform S z) := by
    rw [← Complex.coe_smul, ← map_smul, Complex.coe_smul, ← map_sub, resolver_balance S x ht]
  rw [hv, inner_real_eq_re_inner, inner_real_eq_re_inner, inner_smul_right,
    inner_smul_right] at hs
  have hf : flip S (c • z) = conj c • flip S z := map_smulₛₗ (antiFlip S) c z
  change ⟪V (c • z) - V (proj S.toClosedSubmodule (c • z)), y⟫_ℝ = 0
  rw [proj_eq_sum, hf, map_smul (transform S), map_add, ← sub_sub, ← map_sub,
    ← smul_sub, map_smul, map_smul, inner_sub_left, inner_real_eq_re_inner,
    inner_real_eq_re_inner, inner_smul_left, inner_smul_left, starRingEnd_self_apply,
    hs, sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Axis
end
