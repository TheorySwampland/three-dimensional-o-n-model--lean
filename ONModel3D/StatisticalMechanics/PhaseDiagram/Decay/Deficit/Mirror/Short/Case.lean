module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Short.Depth

/-! All connected components on one or two ordinary labels. Different coarse layers use the diagonal comparison, and a fine label uses the normal direction for separated depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Short

open Finset

open MeasureTheory Position Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {c : Fin 3}
  {l d J o m u q : ℕ} {s η P C L X Y : ℝ}

open Estimate Resample
variable {τ : ℝ} {t : ℕ}

variable {a e : Tag f n}

open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable {Z : ℕ → ℝ}

structure Control (A : Layout B f) (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (g W R k K : ℕ) (ε b : ℝ) (n : ℕ) (Z : ℕ → ℝ) : Prop where
  good : A.Good g W R k K ε b
  reflection : IsReflectionPositiveState ν.toMeasure
  symmetry : IsSpinSymmetric ν
  order : 0 < K
  one : 0 ≤ Z 1
  alone : ∀ (r : Fin n → Fin B) (D : Finset (Tag f n)), #D ≤ 2 →
    ∀ t, Alone A K r D t → |A.block i j ν R K r D| ≤ Z #D
  close : ∀ (r : Fin n → Fin B) (D : Finset (Tag f n)), #D = 2 → (∀ a ∈ D, a ∉ A.except n) →
    ∀ g' W', g ≤ g' → W' ≤ W → g' ≤ W' → W' ≤ Position.band K * g' →
    (∀ a ∈ D, g' ≤ depth A r a ∧ depth A r a ≤ W') → |A.block i j ν R K r D| ≤ Z #D

theorem Control.single (h : Control A i j ν g W R k K ε b n Z) (r : Fin n → Fin B)
    (a : Tag f n) (ho : ∀ x ∈ ({a} : Finset (Tag f n)), x ∉ A.except n) :
    |A.block i j ν R K r {a}| ≤ Z #({a} : Finset (Tag f n)) := by
  cases a with
  | inr t =>
    rw [Small.single_coarse h.good h.reflection h.symmetry h.order,abs_zero,card_singleton]
    exact h.one
  | inl t =>
    exact h.alone r _ (by simp) t ⟨by simp,ho,fun _ he hn => (hn (mem_singleton.1 he)).elim⟩

theorem Control.fine (h : Control A i j ν g W R k K ε b n Z) (r : Fin n → Fin B)
    (t : Fin f) (e : Tag f n) (hd : #({.inl t,e} : Finset (Tag f n)) = 2)
    (ho : ∀ x ∈ ({.inl t,e} : Finset (Tag f n)), x ∉ A.except n) :
    |A.block i j ν R K r {.inl t,e}| ≤ Z #({.inl t,e} : Finset (Tag f n)) := by
  let x := A.w (A.l t)
  let y := depth A r e
  by_cases hc : Position.band K * x ≤ y ∨ Position.band K * y ≤ x
  · refine h.alone r _ hd.le t ⟨by simp,ho,?_⟩
    intro a ha hn
    obtain rfl : a = e := mem_singleton.1 ((mem_insert.1 ha).resolve_left hn)
    exact hc
  · push Not at hc
    have hx := h.good.layers.depth (A.l t)
    have hy := bounds h.good r e
    have hg : g ≤ min x y := le_min hx.1 hy.1
    have hw : max x y ≤ W := max_le hx.2 hy.2
    refine h.close r _ hd ho _ _ hg hw (min_le_max) ?_ ?_
    · rcases le_total x y with hle | hle
      · rw [min_eq_left hle,max_eq_right hle]
        exact hc.1.le
      · rw [min_eq_right hle,max_eq_left hle]
        exact hc.2.le
    · intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact ⟨min_le_left _ _,le_max_left _ _⟩
      · rw [mem_singleton.1 ha]
        exact ⟨min_le_right _ _,le_max_right _ _⟩

theorem Control.coarse (h : Control A i j ν g W R k K ε b n Z) (r : Fin n → Fin B)
    (l l' : Fin n) (hne : (Sum.inr l : Tag f n) ≠ .inr l')
    (hd : #({.inr l,.inr l'} : Finset (Tag f n)) = 2)
    (ho : ∀ x ∈ ({.inr l,.inr l'} : Finset (Tag f n)), x ∉ A.except n) :
    |A.block i j ν R K r {.inr l,.inr l'}| ≤ Z #({.inr l,.inr l'} : Finset (Tag f n)) := by
  refine diagonal h.good h.reflection h.symmetry h.order r (fun e => hne (congrArg Sum.inr e))
    fun p => ?_
  obtain ⟨hg,hw⟩ := h.good.layers.depth p
  refine h.close _ _ hd ho _ _ hg hw le_rfl
    (Nat.le_mul_of_pos_left _ (by have := band_ge K; omega)) ?_
  intro a ha
  rcases mem_insert.1 ha with rfl | ha
  · exact ⟨le_rfl,le_rfl⟩
  · rw [mem_singleton.1 ha]
    exact ⟨le_rfl,le_rfl⟩

theorem Control.result (h : Control A i j ν g W R k K ε b n Z) (r : Fin n → Fin B)
    (hd : 0 < #D) (hm : #D ≤ 2) (ho : ∀ a ∈ D, a ∉ A.except n) :
    |A.block i j ν R K r D| ≤ Z #D := by
  rcases (show #D = 1 ∨ #D = 2 by omega) with h₁ | h₂
  · obtain ⟨a,rfl⟩ := card_eq_one.1 h₁
    exact h.single r a ho
  · obtain ⟨a,e,hne,rfl⟩ := card_eq_two.1 h₂
    rcases a with t | l
    · exact h.fine r t e h₂ ho
    rcases e with t | l'
    · rw [pair_comm] at ho h₂ ⊢
      exact h.fine r t _ h₂ ho
    · exact h.coarse r l l' hne h₂ ho

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Short
end
