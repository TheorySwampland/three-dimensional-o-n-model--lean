module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix.Continuation

/-! Local observation rows from the true finite joint laws, with
normalization on every complete prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix

open Sparse Filter Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω] {T : Tree Ω}

/-- Read only the local prior and the new symbol. On a fixed prefix
the local observation must distinguish all possible extensions, and
each locally possible extension must be allowed. -/
structure Reading (T : Tree Ω) [Fintype Ω] where
  Old : ℕ → Type
  New : ℕ → Type
  before : ∀ i, T.Key i → Old i
  after : ∀ i, T.Key (i+1) → New i
  previous : ∀ i, New i → Old i
  consistent : ∀ i z, previous i (after i z) = before i (T.prior i z)
  distinct : ∀ i < T.length, ∀ y ∈ T.keys i, Set.InjOn (after i) (T.children i y)
  complete : ∀ i < T.length, ∀ y ∈ T.keys i, ∀ u ∈ values (after i ∘ T.key (i+1)),
    previous i u = before i y → ∃ z ∈ T.children i y, after i z = u

namespace Reading

variable (V : Reading T) (p q : Law Ω)

def old (i : ℕ) := V.before i ∘ T.key i
def joint (i : ℕ) := V.after i ∘ T.key (i+1)

def transition (i : ℕ) : Transition (pair p q) where
  joint := marginal p q (V.joint i)
  prior := marginal p q (V.old i)

/-- Positive local *prior* probabilities are sufficient. The
complete prefix masses may still vanish. -/
def Supported : Prop :=
  ∀ i < T.length, ∀ y ∈ T.keys i, 0 < collect (V.old i) p.prob (V.before i y)

def kernel (i : ℕ) (z : T.Key (i+1)) :=
  collect (V.joint i) p.prob (V.after i z) /
    collect (V.old i) p.prob (V.before i (T.prior i z))

theorem compatible (i : ℕ) : V.previous i ∘ V.joint i = V.old i := by
  ext x
  exact (V.consistent i _).trans (congrArg _ (T.forget i x))

theorem aggregate {i : ℕ} (hi : i < T.length) {y : T.Key i} (hy : y ∈ T.keys i) :
    ∑ z ∈ T.children i y, collect (V.joint i) p.prob (V.after i z) =
      collect (V.old i) p.prob (V.before i y) := by
  have hm := combined (V.joint i) (V.previous i) p.prob (V.before i y)
  rw [V.compatible] at hm
  have he : ∑ z ∈ T.children i y, collect (V.joint i) p.prob (V.after i z) =
        ∑ u ∈ values (V.joint i) with V.previous i u = V.before i y,
          collect (V.joint i) p.prob u := by
      apply sum_bij (fun z _ => V.after i z)
      · intro z hz
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
        refine mem_filter.mpr ⟨?_, (V.consistent i z).trans (congrArg _ h₂)⟩
        obtain ⟨x,_,rfl⟩ := mem_image.mp h₁
        exact attained (V.joint i) x
      · exact fun _ h₁ _ h₂ => V.distinct i hi y hy h₁ h₂
      · intro u hu
        obtain ⟨z,hz,he⟩ := V.complete i hi y hy u (mem_filter.mp hu).1 (mem_filter.mp hu).2
        exact ⟨z,hz,he⟩
      · exact fun _ _ => rfl
  exact he.trans hm

theorem rows (hp : V.Supported p) : T.Rows (V.kernel p) := by
  intro i hi y hy
  calc
    _ = ∑ z ∈ T.children i y, collect (V.joint i) p.prob (V.after i z) /
        collect (V.old i) p.prob (V.before i y) := by
      refine sum_congr rfl fun z hz => ?_
      rw [kernel, (mem_filter.mp hz).2]
    _ = 1 := by
      simp only [div_eq_mul_inv, ← sum_mul]
      rw [V.aggregate p hi hy, mul_inv_cancel₀ (hp i hi y hy).ne']

def history : History where
  law := pair p q
  length := T.length
  step := V.transition p q
  left := T.edge p
  right := T.edge q
  l_nonneg := fun i _ x _ => T.edge_nonneg p i x
  r_nonneg := fun i _ x _ => T.edge_nonneg q i x
  l_path := T.law p
  r_path := T.law q

theorem left : (fun i => (V.transition p q i).left) = T.localEdge (V.kernel p) := by
  ext i x
  change Ω at x
  change collect (V.joint i) p.prob (V.joint i x) /
    collect (V.old i) p.prob (V.before i (T.key i x)) =
      collect (V.joint i) p.prob (V.joint i x) /
        collect (V.old i) p.prob (V.before i (T.prior i (T.key (i+1) x)))
  rw [T.forget]

theorem right : (fun i => (V.transition p q i).right) = T.localEdge (V.kernel q) := by
  ext i x
  change Ω at x
  change collect (V.joint i) q.prob (V.joint i x) /
    collect (V.old i) q.prob (V.before i (T.key i x)) =
      collect (V.joint i) q.prob (V.joint i x) /
        collect (V.old i) q.prob (V.before i (T.prior i (T.key (i+1) x)))
  rw [T.forget]

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix
