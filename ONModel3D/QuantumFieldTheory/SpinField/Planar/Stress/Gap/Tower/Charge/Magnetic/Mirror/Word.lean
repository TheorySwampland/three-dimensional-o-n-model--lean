module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Permute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel.Split

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel.Product

/-! # Words in the known label basis -/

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

abbrev Tag := Fin 2 ⊕ Fin 3 × Fin 3

def tag (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι) : Tag → ι := Sum.elim σ τ

def tensor : Tag → Fin 2 ⊕ Tensor := Sum.map id Insertion.pair

def sign : Tag → ℝ := Sum.elim (fun _ => 1) tensorSign

def encode (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι) (a : ι) : Tag := by
  classical
  exact if h : a ∈ Set.range σ then .inl h.choose else
    if h : a ∈ Set.range τ then .inr h.choose else .inl 0

theorem label_encode {a : ι} (ha : a ∈ Set.range σ ∨ a ∈ Set.range τ) :
    tag σ τ (encode σ τ a) = a := by
  unfold encode
  split
  · rename_i h
    exact h.choose_spec
  split
  · rename_i h
    exact h.choose_spec
  tauto

theorem sign_encode (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι) (a : ι) :
    parity σ τ a = sign (encode σ τ a) := by
  unfold parity encode
  split_ifs <;> rfl

def ok (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι) (l : Fin m → Tag) : Prop :=
  ∀ i, parity σ τ (tag σ τ (l i)) = sign (l i)

structure Above (ρ : ℝ) (y : Config 2 m) : Prop where
  inj : Function.Injective y
  high : ∀ i, ρ < y i 0

def word (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι) (l : Fin m → Tag)
    (hy : Above ρ y) : Positive σ τ ρ where
  length := m
  label := tag σ τ ∘ l
  point := y
  distinct := hy.inj
  above := hy.high
  known i := by
    rw [Function.comp_apply]
    cases l i with
    | inl a => exact Or.inl ⟨a,rfl⟩
    | inr a => exact Or.inr ⟨a,rfl⟩

theorem represent (p : Positive σ τ ρ) :
    ∃ (l : Fin p.length → Tag) (hp : Above ρ p.point), ok σ τ l ∧ word σ τ l hp = p := by
  refine ⟨encode σ τ ∘ p.label, ⟨p.distinct,p.above⟩,?_,?_⟩
  · intro i
    rw [Function.comp_apply, label_encode (p.known i), sign_encode]
  have he : tag σ τ ∘ (encode σ τ ∘ p.label) = p.label :=
    funext fun i => label_encode (p.known i)
  simp only [word, he]

theorem comp_append {α β : Type} (f : α → β) (l : Fin m → α) (r : Fin k → α) :
    f ∘ Fin.append l r = Fin.append (f ∘ l) (f ∘ r) := by
  funext i
  cases i using Fin.addCases <;> simp

theorem word_sign (l : Fin m → Tag) (hy : Above ρ y) (hl : ok σ τ l) :
    (word σ τ l hy).sign = ∏ i, sign (l i) :=
  Finset.prod_congr rfl fun i _ => hl i

theorem known_gram {G : ScalarStressKernel 2 (Fin 2)} (hk : Known H σ τ G)
    {v : Config 2 k} (l : Fin m → Tag) (hy : Above ρ y)
    (r : Fin k → Tag) (hv : Above ρ v) :
    gram H (word σ τ l hy) (word σ τ r hv) =
      (word σ τ r hv).sign * G (m+k) (Fin.append (tensor ∘ l) (tensor ∘ r))
        (Fin.append y (reflect ρ ∘ v)) := by
  have hi : Function.Injective (Fin.append y (reflect ρ ∘ v)) :=
    Fin.append_injective_iff.mpr ⟨hy.inj, (reflect_involutive ρ).injective.comp hv.inj,
      fun i j he => (((word σ τ r hv).mirror.below j).trans (hy.high i)).ne
        (congrFun he.symm 0)⟩
  have he := hk (Fin.append l r) hi
  rw [comp_append, comp_append] at he
  exact congrArg ((word σ τ r hv).sign * ·) he

theorem Above.comp (h : Above ρ y) (e : Equiv.Perm (Fin m)) : Above ρ (y ∘ e) :=
  ⟨h.inj.comp e.injective, fun i => h.high (e i)⟩

variable (hk : Known H σ τ (Multiple.kernel ν z Δ b))

include hk in
theorem permuted {v : Config 2 k} (l : Fin m → Tag) (hy : Above ρ y)
    (r : Fin k → Tag) (hv : Above ρ v) (e : Equiv.Perm (Fin m)) :
    gram H (word σ τ (l ∘ e) (hy.comp e)) (word σ τ r hv) =
      gram H (word σ τ l hy) (word σ τ r hv) := by
  rw [known_gram hk, known_gram hk]
  refine congrArg ((word σ τ r hv).sign * ·) ?_
  apply Multiple.kernel_eq
  intro t j ξ
  simp only [Multiple.integrand, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Function.comp_apply]
  exact congrArg (· * _) (Equiv.prod_comp e fun i =>
    Multiple.factor z Δ b t j (tensor (l i)) (meshSite j (y i)) ξ)

include hk in
theorem permuted_mem (g : Geometry H σ τ ρ) (l : Fin m → Tag) (hy : Above ρ y)
    (e : Equiv.Perm (Fin m))
    (he : g.point (word σ τ (l ∘ e) (hy.comp e)) ∈ g.magnetic.topologicalClosure) :
    g.point (word σ τ l hy) ∈ g.magnetic.topologicalClosure := by
  let p := word σ τ l hy
  let q := word σ τ (l ∘ e) (hy.comp e)
  have hz : dist (g.point p) (g.point q) = 0 := by
    rw [dist_eq_norm, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [g.inner_point,p,q]
    rw [permuted hk l hy l hy e, permuted hk l hy (l ∘ e) (hy.comp e) e, sub_self]
  have hh : g.point p ∈ closure (g.magnetic.topologicalClosure : Set g.Space) :=
    Metric.mem_closure_iff.mpr fun _ hδ => ⟨_,he,hz.trans_lt hδ⟩
  rwa [g.magnetic.isClosed_topologicalClosure.closure_eq] at hh

def cost (a : Tag) : ℕ := Sum.elim (fun _ => 0) (fun _ => 1) a

def count (l : Fin m → Tag) : ℕ := ∑ i, cost (l i)

def opened (l : Fin m → Tag) (i : Index) : Fin (m+2) → Tag :=
  Fin.cons (.inl (color i)) (Fin.cons (.inl (color i)) l)

theorem count_opened (l : Fin m → Tag) (i : Index) :
    count (opened l i) = count l := by
  simp [count, opened, Fin.sum_univ_succ, cost]

theorem count_cons (l : Fin m → Tag) (s : Fin 3 × Fin 3) :
    count (Fin.cons (.inr s) l) = 1 + count l := by
  simp [count, Fin.sum_univ_succ, cost]

theorem ok.opened {l : Fin m → Tag} (hl : ok σ τ (Fin.cons (.inr s) l))
    (i : Index) : ok σ τ (opened l i) := by
  intro j
  cases j using Fin.cases with
  | zero => exact parity_spin σ τ _
  | succ j =>
    cases j using Fin.cases with
    | zero => exact parity_spin σ τ _
    | succ j => exact hl j.succ

theorem pure_mem (g : Geometry H σ τ ρ) (l : Fin m → Tag) (hy : Above ρ y)
    (hp : ∀ i, ∃ a, l i = .inl a) :
    g.point (word σ τ l hy) ∈ g.magnetic.topologicalClosure := by
  choose a ha using hp
  let w : Word (Fin 2) ρ :=
    ⟨m,a,reflect ρ ∘ y,(reflect_involutive ρ).injective.comp hy.inj,
      fun i => by simp only [Function.comp_apply, reflect_zero]; linarith [hy.high i]⟩
  have hh : word σ τ l hy = lift σ τ w := by
    have hf : reflect ρ ∘ (reflect ρ ∘ y) = y := funext fun _ => reflect_involutive ρ _
    have he : tag σ τ ∘ l = σ ∘ a := by
      funext i
      rw [Function.comp_apply, ha i]
      rfl
    simp only [word, lift, w, hf, he]
  rw [hh]
  exact g.magnetic.le_topologicalClosure (Submodule.subset_span ⟨w,rfl⟩)

end Basis

end Tower.Charge.Magnetic.Mirror
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
