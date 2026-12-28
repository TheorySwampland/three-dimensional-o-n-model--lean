module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Rich

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Finite linear combinations with a reflected Gram matrix -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
namespace Tower.Charge.Magnetic.Mirror

open scoped RealInnerProductSpace

structure PositiveForm {X : Type} (g : X → X → ℝ) : Prop where
  symm : ∀ p q, g p q = g q p
  nonneg : ∀ {I : Type} [Fintype I] (u : I → X) (c : I → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j * g (u i) (u j)

variable {X : Type} {g : X → X → ℝ}

def BoundedRow (g : X → X → ℝ) (F : X → ℝ) : Prop :=
  ∃ C : ℝ, ∀ {I : Type} [Fintype I] (u : I → X) (c : I → ℝ),
    2 * (∑ i, c i * F (u i)) - (∑ i, ∑ j, c i * c j * g (u i) (u j)) ≤ C

namespace PositiveForm

variable (h : PositiveForm g)

def Space (_ : PositiveForm g) := X →₀ ℝ

instance : AddCommGroup (h.Space) := inferInstanceAs (AddCommGroup (X →₀ ℝ))
instance : Module ℝ (h.Space) := inferInstanceAs (Module ℝ (X →₀ ℝ))

def embed : (X →₀ ℝ) ≃ₗ[ℝ] h.Space where
  toFun f := f
  invFun f := f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pair (g : X → X → ℝ) (v w : X →₀ ℝ) :=
  v.sum fun x c => w.sum fun y d => c * d * g x y

theorem pair_nonneg (h : PositiveForm g) (v : X →₀ ℝ) : 0 ≤ pair g v v := by
  have hs := h.nonneg (fun i : v.support => i.val) (fun i => v i.val)
  simpa only [pair, Finsupp.sum, ← Finset.sum_attach v.support, Finset.univ_eq_attach] using hs

instance core : PreInnerProductSpace.Core ℝ (h.Space) where
  inner f w := pair g (h.embed.symm f) (h.embed.symm w)
  conj_inner_symm f g := by
    unfold pair
    rw [Finsupp.sum_comm]
    simp only [starRingEnd_apply, star_trivial]
    refine Finsupp.sum_congr fun a _ => Finsupp.sum_congr fun b _ => ?_
    rw [h.symm]
    ring
  re_inner_nonneg f := h.pair_nonneg _
  add_left f g h := by
    rw [map_add]
    unfold pair
    rw [Finsupp.sum_add_index'] <;> simp [add_mul, Finsupp.sum_add]
  smul_left f g c := by
    rw [map_smul]
    unfold pair
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, ← mul_assoc]

instance : SeminormedAddCommGroup (h.Space) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (h.Space) := InnerProductSpace.ofCore (h.core)

def point (x : X) : h.Space := h.embed (.single x 1)

theorem inner_point (x y : X) : ⟪h.point x, h.point y⟫ = g x y := by
  change pair g (.single x 1) (.single y 1) = _
  simp [pair, Finsupp.sum_single_index]

def functional (F : X → ℝ) : h.Space →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ F).comp h.embed.symm.toLinearMap

theorem functional_point (F : X → ℝ) (x : X) : h.functional F (h.point x) = F x := by
  simp [functional, point]

theorem expand (v : h.Space) :
    ∃ (I : Type) (_ : Fintype I) (x : I → X) (c : I → ℝ), v = ∑ i, c i • h.point (x i) := by
  let w := h.embed.symm v
  refine ⟨↥w.support, inferInstance, Subtype.val, fun i => w i.val, ?_⟩
  have he : ∑ x ∈ w.support, Finsupp.single x (w x) = w := Finsupp.sum_single _
  rw [Finset.univ_eq_attach, Finset.sum_attach w.support (fun x => w x • h.point x)]
  simp only [point, ← map_smul, ← map_sum, Finsupp.smul_single, smul_eq_mul, mul_one, he]
  exact (h.embed.apply_symm_apply v).symm

theorem inner_sums {I J : Type} [Fintype I] [Fintype J]
    (x : I → X) (c : I → ℝ) (y : J → X) (d : J → ℝ) :
    ⟪∑ i, c i • h.point (x i), ∑ j, d j • h.point (y j)⟫ =
      ∑ i, ∑ j, c i * d j * g (x i) (y j) := by
  rw [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, h.inner_point,
    mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem near {F : X → ℝ} (hf : BoundedRow g F) {ε : ℝ} (he : 0 < ε) :
    ∃ z : h.Space, ∀ v : h.Space,
      |h.functional F v - ⟪v,z⟫| ≤ ε * ‖v‖ := by
  let score (v : h.Space) := 2 * h.functional F v - ⟪v,v⟫
  obtain ⟨C,hC⟩ := hf
  have hb : BddAbove (Set.range score) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨v,rfl⟩
    obtain ⟨I,f,x,c,rfl⟩ := h.expand v
    simpa only [score, map_sum, map_smul, smul_eq_mul, h.functional_point, h.inner_sums]
      using hC x c
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := exists_lt_of_lt_csSup (Set.range_nonempty score)
    (sub_lt_self _ (sq_pos_of_pos he))
  refine ⟨z, fun v => ?_⟩
  have hq (t : ℝ) :
      0 ≤ ⟪v,v⟫ * (t*t) + (-2 * (h.functional F v - ⟪v,z⟫)) * t + ε ^ 2 := by
    have hp := le_csSup hb (Set.mem_range_self (f := score) (z + t • v))
    simp only [score, map_add, map_smul, smul_eq_mul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm v z] at hp hz
    linarith
  have hd := discrim_le_zero hq
  rw [discrim, real_inner_self_eq_norm_sq] at hd
  apply le_of_sq_le_sq _ (mul_nonneg he.le (norm_nonneg _))
  rw [sq_abs, mul_pow]
  linarith

end PositiveForm

variable {ι : Type} {ρ : ℝ} {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
    {H : PointSource.Collection ι}

def lift (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι)
    (u : Word (Fin 2) ρ) : Positive σ τ ρ :=
  ⟨u.length, σ ∘ u.label, reflect ρ ∘ u.point,
    (reflect_involutive ρ).injective.comp u.distinct,
    fun i => by simp only [Function.comp_apply, reflect_zero]; linarith [u.below i],
    fun i => Or.inl ⟨_,rfl⟩⟩

@[simp] theorem parity_spin (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι) (i : Fin 2) :
    parity σ τ (σ i) = 1 := by
  simp [parity]

theorem gram_lift (p : Positive σ τ ρ) (u : Word (Fin 2) ρ) :
    gram H p (lift σ τ u) = B H p (u.map σ) := by
  have he : reflect ρ ∘ (reflect ρ ∘ u.point) = u.point :=
    funext fun i => reflect_involutive ρ _
  simp [gram, Positive.sign, B, Positive.mirror, Word.map, lift, he]

abbrev Geometry (H : PointSource.Collection ι) (σ : Fin 2 → ι)
    (τ : Fin 3 × Fin 3 → ι) (ρ : ℝ) :=
  PositiveForm (gram (σ := σ) (τ := τ) (ρ := ρ) H)

namespace Geometry

variable (g : Geometry H σ τ ρ)

def magnetic : Submodule ℝ g.Space :=
  Submodule.span ℝ (Set.range fun u : Word (Fin 2) ρ => g.point (lift σ τ u))

def generated : Prop :=
  ∀ p : Positive σ τ ρ, g.point p ∈ g.magnetic.topologicalClosure

theorem generated.all {g : Geometry H σ τ ρ} (hg : g.generated) (v : g.Space) :
    v ∈ g.magnetic.topologicalClosure := by
  obtain ⟨I,f,x,c,rfl⟩ := g.expand v
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hg (x i))

theorem express {v : g.Space} (hv : v ∈ g.magnetic) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (u : Fin N → Word (Fin 2) ρ),
      ∀ p : Positive σ τ ρ, ⟪g.point p,v⟫ = ∑ i, c i * B H p ((u i).map σ) := by
  obtain ⟨d,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  let e := (Fintype.equivFin ↥d.support).symm
  refine ⟨_,fun i => d (e i),fun i => e i,?_⟩
  intro p
  simp only [Finsupp.sum, inner_sum, real_inner_smul_right, g.inner_point, gram_lift]
  rw [← Finset.sum_attach]
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

theorem approximate (hg : g.generated) (w : Word ι ρ)
    (hb : BoundedRow (gram (σ := σ) (τ := τ) H) (fun p => B H p w))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (u : Fin N → Word (Fin 2) ρ), Approx H w ε c u σ τ := by
  let F := fun p : Positive σ τ ρ => B H p w
  obtain ⟨z,hz⟩ := g.near hb (half_pos he)
  obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp (hg.all z) (ε/2) (half_pos he)
  rw [dist_eq_norm] at hd
  have hh (x : g.Space) :
      (g.functional F x - ⟪x,v⟫) ^ 2 ≤ ε ^ 2 * ⟪x,x⟫ := by
    have hle : |g.functional F x - ⟪x,v⟫| ≤ ε * ‖x‖ := by
      have ha := (abs_real_inner_le_norm x (z-v)).trans
        (mul_le_mul_of_nonneg_left hd.le (norm_nonneg x))
      rw [inner_sub_right] at ha
      exact (abs_sub_le _ ⟪x,z⟫ _).trans ((add_le_add (hz x) ha).trans_eq (by ring))
    rw [real_inner_self_eq_norm_sq, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  obtain ⟨N,c,u,hu⟩ := g.express hv
  refine ⟨N,c,u,?_,?_⟩
  · intro p
    simpa only [g.functional_point, hu, g.inner_point, F, error] using hh (g.point p)
  intro p q
  have hq := hh (g.point p - g.point q)
  simp only [map_sub, g.functional_point, inner_sub_left, inner_sub_right, hu, g.inner_point,
    F] at hq
  unfold error
  convert hq using 1 <;> ring

end Geometry

end Tower.Charge.Magnetic.Mirror
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
