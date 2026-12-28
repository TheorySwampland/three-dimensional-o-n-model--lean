module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Word

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel.Product

/-!
# One positive tensor slot and its reflected square

All products are first evaluated with the two new positions
distinct. The algebra of the finite products orders the new legs
before the unchanged, possibly mixed, spectator list.
-/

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

variable {ι : Type} {ρ : ℝ} {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
    {H : PointSource.Collection ι}

open Insertion.Radial (Index color dir)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ b t : ℝ}
    {m k : ℕ} {x : Point 2} {y : Config 2 m} {s : Fin 3 × Fin 3}

namespace Basis

def Ready (ρ : ℝ) (x : Point 2) (y : Config 2 m) (t : ℝ) : Prop :=
  ∀ i : Index, Above ρ (Multiple.pair t (x,y) i)

theorem ready (hy : Above ρ (Fin.cons x y)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Ready ρ x y t := by
  have hi : Function.Injective (Fin.cons x (Fin.append ![] y)) := by
    rw [Fin.cons_injective_iff]
    obtain ⟨hn,hj⟩ := Fin.cons_injective_iff.mp hy.inj
    refine ⟨?_, Fin.append_injective_iff.mpr
      ⟨Function.injective_of_subsingleton _, hj, fun i => Fin.elim0 i⟩⟩
    rintro ⟨i,he⟩
    cases i using Fin.addCases with
    | left i => exact Fin.elim0 i
    | right i => exact hn ⟨i,(Fin.append_right ![] y i).symm.trans he⟩
  have hx : ρ < x 0 := hy.high 0
  unfold Ready
  refine eventually_all.mpr fun i => ?_
  have hu : Tendsto (fun t : ℝ => t • dir i) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_smul] using!
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).smul_const (dir i)
  have hv := tendsto_pi_nhds.mp hu 0
  filter_upwards [Multiple.pair_distinct hi,
    ((tendsto_const_nhds (x := x 0)).add hv).eventually_const_lt
      (show ρ < x 0 + (0 : Point 2) 0 by simpa using hx),
    ((tendsto_const_nhds (x := x 0)).sub hv).eventually_const_lt
      (show ρ < x 0 - (0 : Point 2) 0 by simpa using hx)] with t ht hp hm
  refine ⟨(Fin.append_injective_iff.mp (ht i)).2.1, ?_⟩
  intro j
  cases j using Fin.cases with
  | zero => exact hp
  | succ j =>
    cases j using Fin.cases with
    | zero => exact hm
    | succ j => exact hy.high j.succ

def tailPoints (ρ : ℝ) (y : Config 2 m) :=
  Fin.append y (reflect ρ ∘ y)

def tailLabels (l : Fin m → Tag) :=
  Fin.append (tensor ∘ l) (tensor ∘ l)

theorem separate (hy : Above ρ (Fin.cons x y)) :
    Function.Injective (Fin.cons x (Fin.cons (reflect ρ x) (tailPoints ρ y))) ∧
    Function.Injective (Fin.cons (reflect ρ x) (Fin.cons x (tailPoints ρ y))) := by
  obtain ⟨hx,hv⟩ := Fin.cons_injective_iff.mp hy.inj
  have hl : ρ < x 0 := hy.high 0
  have hu (i : Fin m) : ρ < y i 0 := hy.high i.succ
  have hr : reflect ρ x 0 < ρ := by rw [reflect_zero]; linarith only [hl]
  have hr' (i : Fin m) : reflect ρ (y i) 0 < ρ := by
    rw [reflect_zero]
    linarith only [hu i]
  have hi : Function.Injective (tailPoints ρ y) :=
    Fin.append_injective_iff.mpr ⟨hv,(reflect_involutive ρ).injective.comp hv,
      fun i j he => ((hr' j).trans (hu i)).ne (congrFun he.symm 0)⟩
  have hn : x ∉ Set.range (tailPoints ρ y) := by
    rintro ⟨i,he⟩
    unfold tailPoints at he
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left] at he; exact hx ⟨i,he⟩
    | right i => rw [Fin.append_right] at he; exact ((hr' i).trans hl).ne (congrFun he 0)
  have hu' : reflect ρ x ∉ Set.range (tailPoints ρ y) := by
    rintro ⟨i,he⟩
    unfold tailPoints at he
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left] at he; exact (hr.trans (hu i)).ne (congrFun he.symm 0)
    | right i =>
      rw [Fin.append_right] at he
      exact hx ⟨i,(reflect_involutive ρ).injective he⟩
  have he : reflect ρ x ≠ x := fun he => (hr.trans hl).ne (congrFun he 0)
  simp only [Fin.cons_injective_iff, Fin.range_cons, Set.mem_insert_iff, not_or]
  exact ⟨⟨⟨he.symm,hn⟩,hu',hi⟩,⟨⟨he,hu'⟩,hn,hi⟩⟩

variable (hk : Known H σ τ (Multiple.kernel ν z Δ b))
    {l : Fin m → Tag} (hl : ok σ τ (Fin.cons (.inr s) l))

def head (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι)
    (s : Fin 3 × Fin 3) (l : Fin m → Tag) (hy : Above ρ (Fin.cons x y)) :=
  word σ τ (Fin.cons (.inr s) l) hy

def branch (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι)
    (l : Fin m → Tag) (ht : Ready ρ x y t) (i : Index) :=
  word σ τ (opened l i) (ht i)

def tailSign (l : Fin m → Tag) := ∏ i, sign (l i)

def marked (s : Fin 3 × Fin 3) (a : Fin k → Fin 2 ⊕ Tensor) : Fin (k+1) → Fin 2 ⊕ Tensor :=
  Fin.cons (.inr (Insertion.pair s)) a

private theorem integrand_append (z : Spacing → Spacing) (Δ b r : ℝ) (j : ℕ)
    (ξ : SpinConfiguration 2) (l : Fin m → Fin 2 ⊕ Tensor) (a : Fin k → Fin 2 ⊕ Tensor)
    (y : Config 2 m) (v : Config 2 k) :
    Multiple.integrand z Δ b r j ξ (Fin.append l a) (Fin.append y v) =
      Multiple.integrand z Δ b r j ξ l y * Multiple.integrand z Δ b r j ξ a v := by
  simp only [Multiple.integrand, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

include hk hl in
theorem head_gram (hy : Above ρ (Fin.cons x y)) {x₁ x₂ : Point 2}
    (hp : (x₁ = x ∧ x₂ = reflect ρ x) ∨ (x₁ = reflect ρ x ∧ x₂ = x)) :
    gram H (head σ τ s l hy) (head σ τ s l hy) =
      (tensorSign s * tailSign l) *
        Multiple.kernel ν z Δ b (m+m+2) (marked s (marked s (tailLabels l)))
          (Fin.cons x₁ (Fin.cons x₂ (tailPoints ρ y))) := by
  rw [head, known_gram hk, word_sign _ _ hl, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  refine congrArg ((tensorSign s * tailSign l) * ·) ?_
  apply Multiple.kernel_eq
  intro r j ξ
  rw [integrand_append]
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [marked, tailPoints, tailLabels, Fin.comp_cons, integrand_append,
      Multiple.integrand_cons, tensor, Sum.map_inr] <;> ring

include hk hl in
theorem cross_gram (hy : Above ρ (Fin.cons x y)) (ht : Ready ρ x y t) (i : Index) :
    gram H (branch σ τ l ht i) (head σ τ s l hy) =
      (tensorSign s * tailSign l) *
        Multiple.kernel ν z Δ b (m+m+3) (colors i (marked s (tailLabels l)))
          (Multiple.pair t (x,Fin.cons (reflect ρ x) (tailPoints ρ y)) i) := by
  rw [branch, head, known_gram hk, word_sign _ _ hl, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  refine congrArg ((tensorSign s * tailSign l) * ·) ?_
  apply Multiple.kernel_eq
  intro r j ξ
  rw [integrand_append]
  simp only [marked, tailPoints, tailLabels, opened, colors, Multiple.pair,
    Fin.comp_cons, integrand_append, Multiple.integrand_cons, tensor, Sum.map_inr,
    Sum.map_inl, id_eq]
  ring

include hk hl in
theorem branch_gram (ht : Ready ρ x y t) (i j : Index) :
    gram H (branch σ τ l ht i) (branch σ τ l ht j) =
      tailSign l * Multiple.kernel ν z Δ b (m+m+4) (colors j (colors i (tailLabels l)))
        (Fin.cons (reflect ρ (x + t • dir j)) (Fin.cons (reflect ρ (x - t • dir j))
          (Multiple.pair t (x,tailPoints ρ y) i))) := by
  rw [branch, branch, known_gram hk, word_sign _ _ (hl.opened j)]
  have he : (∏ k, sign (opened l j k)) = tailSign l := by
    simp [opened, Fin.prod_univ_succ, sign, tailSign]
  rw [he]
  refine congrArg (tailSign l * ·) ?_
  apply Multiple.kernel_eq
  intro r n ξ
  rw [integrand_append]
  simp only [tailPoints, tailLabels, opened, colors, Multiple.pair,
    Fin.comp_cons, integrand_append, Multiple.integrand_cons, tensor, Sum.map_inl, id_eq]
  ring

end Basis

end Tower.Charge.Magnetic.Mirror
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
