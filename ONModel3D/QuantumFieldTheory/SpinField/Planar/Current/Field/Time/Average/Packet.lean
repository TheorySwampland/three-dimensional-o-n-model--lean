module

public import ONModel3D.Definition
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! Uniform summation of labeled field components. A bound is charged
only once, even when the choice of component, order and signs depends
on the entire tuple. The map to the physical graph need not be injective. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

open scoped Classical
variable {V : Type} {D : Finset Site} {k n : ℕ} {P : Site → V}
    {B C : ℝ} {R S T : List V → ℝ → Prop}

def marks (P : Site → V) (x : Fin k → ↥D) :=
  List.ofFn fun i => P (x i).val

theorem marks_length (P : Site → V) (x : Fin k → ↥D) : (marks P x).length = k :=
  List.length_ofFn

def Packed (D : Finset Site) (P : Site → V) (k : ℕ) (R : List V → ℝ → Prop) (B : ℝ) : Prop :=
  ∃ f : (Fin k → ↥D) → ℝ, (∀ x, 0 ≤ f x) ∧
    (∀ x c, R (marks P x) c → c ≤ f x) ∧ ∑ x, f x ≤ B

theorem Packed.nonneg (h : Packed D P k R B) : 0 ≤ B := by
  obtain ⟨_,hf,_,hb⟩ := h
  exact (Finset.sum_nonneg fun x _ => hf x).trans hb

theorem Packed.mono (h : Packed D P k R B) (hb : B ≤ C) : Packed D P k R C := by
  obtain ⟨f,hf,ha,hu⟩ := h
  exact ⟨f,hf,ha,hu.trans hb⟩

theorem Packed.weaken (h : Packed D P k R B)
    (hs : ∀ (L : List V) c, L.length = k → S L c → ∃ y, R L y ∧ c ≤ y) : Packed D P k S B := by
  obtain ⟨f,hf,ha,hb⟩ := h
  refine ⟨f,hf,?_,hb⟩
  intro x c hc
  obtain ⟨y,hy,he⟩ := hs _ c (marks_length ..) hc
  exact he.trans (ha _ _ hy)

theorem Packed.mul (h : Packed D P k R B) (hc : 0 ≤ C)
    (hs : ∀ (L : List V) c, L.length = k → S L c → ∃ y, R L y ∧ c ≤ C * y) :
    Packed D P k S (C*B) := by
  obtain ⟨f,hf,ha,hb⟩ := h
  refine ⟨fun x => C * f x,fun x => mul_nonneg hc (hf x),?_,?_⟩
  · intro x c hu
    obtain ⟨y,hy,he⟩ := hs _ c (marks_length ..) hu
    exact he.trans (mul_le_mul_of_nonneg_left (ha _ _ hy) hc)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hb hc

theorem Packed.or (h : Packed D P k R B) (g : Packed D P k S C) :
    Packed D P k (fun L c => R L c ∨ S L c) (B+C) := by
  obtain ⟨f,hf,ha,hb⟩ := h
  obtain ⟨g,hg,he,hc⟩ := g
  refine ⟨fun x => f x + g x,fun x => add_nonneg (hf x) (hg x),?_,?_⟩
  · rintro x c (hh|hh)
    · exact le_add_of_le_of_nonneg (ha x c hh) (hg x)
    exact le_add_of_nonneg_of_le (hf x) (he x c hh)
  rw [Finset.sum_add_distrib]
  exact add_le_add hb hc

theorem Packed.union {ι : Type} (I : Finset ι) (F : ι → List V → ℝ → Prop) (b : ι → ℝ)
    (h : ∀ i ∈ I, Packed D P k (F i) (b i)) :
    Packed D P k (fun L c => ∃ i ∈ I, F i L c) (∑ i ∈ I, b i) := by
  unfold Packed at h
  choose! f hf ha hb using h
  refine ⟨fun x => ∑ i ∈ I, f i x,fun x => Finset.sum_nonneg fun i hi => hf i hi x,?_,?_⟩
  · rintro x c ⟨i,hi,hc⟩
    exact (ha i hi x c hc).trans (Finset.single_le_sum (f := fun j => f j x)
      (fun j hj => hf j hj x) hi)
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum hb

theorem Packed.const (hB : 0 ≤ B) (h : ∀ (L : List V) c, L.length = k → R L c → c ≤ B) :
    Packed D P k R ((D.card:ℝ)^k * B) := by
  refine ⟨fun _ => B,fun _ => hB,fun x c => h _ c (marks_length P x),?_⟩
  simp

theorem relabel_marks {L : List V} {x : Fin k → ↥D} (h : (marks P x).Perm L) :
    ∃ σ : Equiv.Perm (Fin k), marks P (x ∘ σ) = L := by
  unfold marks at h
  rw [List.ofFn_eq_map] at h
  have hh := List.mem_permutations.mpr h.symm
  rw [← List.map_permutations] at hh
  obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hh
  have hp := List.mem_permutations.mp hys
  have hl : ys.length = k := hp.length_eq.trans List.length_finRange
  have he : ∀ (α : Type) (A : List α) (n : ℕ), A.length = n → ∃ g : Fin n → α, List.ofFn g = A := by
    rintro α A _ rfl
    exact ⟨_,List.ofFn_get _⟩
  obtain ⟨g,rfl⟩ := he _ ys _ hl
  have hg := List.nodup_ofFn.mp (hp.nodup_iff.mpr (List.nodup_finRange _))
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg),?_⟩
  rw [List.map_ofFn]
  rfl

theorem Packed.perm (h : Packed D P k R B) :
    Packed D P k (fun L c => ∃ M, L.Perm M ∧ R M c) (k.factorial * B) := by
  obtain ⟨f,hf,ha,hb⟩ := h
  refine ⟨fun x => ∑ σ : Equiv.Perm (Fin k), f (x ∘ σ),fun x => Finset.sum_nonneg
    fun _ _ => hf _,?_,?_⟩
  · rintro x c ⟨L,hl,hc⟩
    obtain ⟨σ,rfl⟩ := relabel_marks hl
    exact (ha _ _ hc).trans (Finset.single_le_sum (f := fun τ : Equiv.Perm (Fin k) => f (x ∘ τ))
      (fun _ _ => hf _) (Finset.mem_univ σ))
  rw [Finset.sum_comm]
  have hs (σ : Equiv.Perm (Fin k)) : (∑ x, f (x ∘ σ)) ≤ B :=
    ((Equiv.arrowCongr σ.symm (Equiv.refl ↥D)).sum_comp f).le.trans hb
  refine (Finset.sum_le_sum fun σ _ => hs σ).trans_eq ?_
  simp [Fintype.card_perm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
end
