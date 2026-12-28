module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix.Report

/-! Realize the prefix tree for arbitrary finite strings and
arbitrary retained portions of each old prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix

open Sparse Filter Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} (V : Reading T)

/-- A simple sufficient condition. The abstract tree only requires
positive probabilities of the attainable local priors. -/
theorem Reading.supported_of_positive {p : Law Ω} (hp : ∀ x, 0 < p.prob x) :
    V.Supported p := by
  intro i _ y hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  exact (hp x).trans_le (single_le_sum (f := p.prob)
    (s := univ.filter fun z => V.old i z = V.before i (T.key i x))
    (fun z _ => p.nonneg z) (mem_filter.mpr ⟨mem_univ _,rfl⟩))

private theorem has_value {U : Type} {f : Ω → U} {u : U} (h : u ∈ values f) :
    ∃ x ∈ (univ : Finset Ω), f x = u := mem_image.mp h

namespace Stream

variable {A : Type} {n : ℕ} (a : A)

/-- Complete prefixes of a finite string. Every unobserved symbol is
padded by the same fixed letter. -/
def prefixAt (i : ℕ) (x : Fin n → A) (j : Fin n) := if j.val < i then x j else a

def letter (i : ℕ) (x : Fin n → A) := if h : i < n then x ⟨i,h⟩ else a

theorem forget (i : ℕ) (x : Fin n → A) :
    prefixAt a i (prefixAt a (i+1) x) = prefixAt a i x := by
  ext j
  by_cases h : j.val < i
  · simp only [prefixAt, ite_eq_left h, ite_eq_left (h.trans (Nat.lt_succ_self i))]
  simp only [prefixAt, ite_eq_right h]

theorem complete (x : Fin n → A) : prefixAt a n x = x :=
  funext fun j => ite_eq_left j.isLt

def tree (n : ℕ) : Tree (Fin n → A) where
  length := n
  Key _ := Fin n → A
  key := prefixAt a
  prior := prefixAt a
  forget := forget a
  root _ _ := by ext; simp [prefixAt]
  final := fun x y h => (complete a x).symm.trans (h.trans (complete a y))

variable [Fintype A]

private theorem pending {i : ℕ} {y : Fin n → A}
    (hy : y ∈ values (prefixAt a i)) {j : Fin n} (hj : i ≤ j.val) : y j = a := by
  obtain ⟨x,_,rfl⟩ := has_value hy
  exact ite_eq_right (not_lt.mpr hj)

private theorem distinguish {i : ℕ} (hi : i < n) {z w : Fin n → A}
    (hz : z ∈ values (prefixAt a (i+1))) (hw : w ∈ values (prefixAt a (i+1)))
    (ht : prefixAt a i z = prefixAt a i w) (hs : letter a i z = letter a i w) : z = w := by
  ext j
  rcases lt_trichotomy j.val i with h | h | h
  · simpa only [prefixAt, ite_eq_left h] using congrFun ht j
  · have hj : j = ⟨i,hi⟩ := Fin.ext h
    rw [hj]
    simpa only [letter, dite_eq_left hi] using hs
  · exact (pending a hz h).trans (pending a hw h).symm

private theorem append {i : ℕ} (hi : i < n) (x : Fin n → A) (u : A) :
    ∃ z ∈ values (prefixAt a (i+1)),
      prefixAt a i z = prefixAt a i x ∧ letter a i z = u := by
  let j : Fin n := ⟨i,hi⟩
  let y := Function.update x j u
  refine ⟨_, attained (prefixAt a (i+1)) y, ?_, ?_⟩
  · rw [forget]
    ext k
    by_cases hk : k.val < i
    · have he : k ≠ j := fun h => hk.ne (congrArg Fin.val h)
      simp only [prefixAt, ite_eq_left hk, y, Function.update_of_ne he]
    simp only [prefixAt, ite_eq_right hk]
  rw [letter, dite_eq_left hi]
  change prefixAt a (i+1) y j = u
  rw [prefixAt, ite_eq_left (show j.val < i+1 from Nat.lt_succ_self _)]
  exact Function.update_self j u x

/-- Any function of the old prefix may be retained as the local
prior. All extensions exist on the full finite record space. -/
def reading {L : ℕ → Type} (near : ∀ i, (Fin n → A) → L i) : Reading (tree a n) where
  Old := L
  New i := L i × A
  before := near
  after i z := (near i (prefixAt a i z), letter a i z)
  previous _ := Prod.fst
  consistent _ _ := rfl
  distinct i hi _ _ := by
    intro z hz w hw he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
    obtain ⟨h₃,h₄⟩ := mem_filter.mp hw
    exact distinguish a hi h₁ h₃ (h₂.trans h₄.symm) (congrArg Prod.snd he)
  complete i hi y hy u _ he := by
    obtain ⟨x,_,rfl⟩ := has_value hy
    obtain ⟨z,hz,h₁,h₂⟩ := append a (n := n) hi x u.2
    refine ⟨z,mem_filter.mpr ⟨hz,h₁⟩,?_⟩
    exact Prod.ext ((congrArg (near i) h₁).trans he.symm) h₂

end Stream

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix
