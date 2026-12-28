module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.MagneticIntegral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.MagneticLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Annulus

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Small

open Wick WardFlux


/-! The last two magnetic coordinates of the Wick bound are interchangeable.
Use the nearest leg last in the pointwise estimate and a specified small
test last in the integral. The latter pays only its ordinary volume. -/

open Finset

variable {n : ℕ} {i a : Fin n} {e : Equiv.Perm (Fin n)}

def Penultimate (e : Equiv.Perm (Fin n)) (i a : Fin n) : Prop :=
  ∀ j, j ≠ i → e j ≤ e a

theorem terminal (i a : Fin n) :
    ∃ e : Equiv.Perm (Fin n), Last e i ∧ Penultimate e i a := by
  obtain ⟨q,hq⟩ := exists_last i
  by_cases h : a = i
  · subst a
    exact ⟨q,hq,fun j _ => hq j⟩
  obtain ⟨b,hb,hm⟩ := (univ.erase i).exists_max_image q ⟨a,mem_erase.mpr ⟨h,mem_univ a⟩⟩
  have hbi := (mem_erase.mp hb).1
  have hi : Equiv.swap a b i = i := Equiv.swap_apply_of_ne_of_ne (Ne.symm h) hbi.symm
  refine ⟨(Equiv.swap a b).trans q, ?_, ?_⟩
  · intro j
    rw [Equiv.trans_apply, Equiv.trans_apply, hi]
    exact hq _
  intro j hj
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left]
  apply hm
  refine mem_erase.mpr ⟨?_,mem_univ _⟩
  exact fun he => hj ((Equiv.swap a b).injective (he.trans hi.symm))

theorem terminal_vertex (he : Last e i) (Δ : ℝ) (y : Config 2 n) :
    magneticVertex Δ e y i = 1 := by
  simp [magneticVertex, fun j => not_lt.mpr (he j)]

theorem penultimate_vertex (he : Last e i) (ha : Penultimate e i a) (hai : a ≠ i)
    (Δ : ℝ) (y : Config 2 n) :
    magneticVertex Δ e y a = 1 + radius (y a - y i)^(-2*Δ) := by
  have hs : univ.filter (e a < e ·) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => by_contra fun hne => h.not_ge (ha j hne), fun h =>
      h.symm ▸ lt_of_le_of_ne (he a) (e.injective.ne hai)⟩
  rw [magneticVertex, hs, sum_singleton]

theorem terminal_swap (he : Last e i) (ha : Penultimate e i a) :
    Last ((Equiv.swap i a).trans e) a ∧ Penultimate ((Equiv.swap i a).trans e) a i := by
  constructor
  · intro j
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_right]
    exact he _
  intro j hj
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left]
  apply ha
  exact fun h => hj ((Equiv.swap i a).injective (h.trans (Equiv.swap_apply_right i a).symm))

private theorem before_terminal (he : Last e i) (ha : Penultimate e i a)
    {k : Fin n} (hki : k ≠ i) (hka : k ≠ a) (Δ : ℝ) (y : Config 2 n) :
    magneticVertex Δ e y k = magneticVertex Δ ((Equiv.swap i a).trans e) y k := by
  have h₁ := lt_of_le_of_ne (he k) (e.injective.ne hki)
  have h₂ := lt_of_le_of_ne (ha k hki) (e.injective.ne hka)
  have heq : univ.filter (e k < e ·) =
      univ.filter (((Equiv.swap i a).trans e) k < ((Equiv.swap i a).trans e) ·) := by

    ext j
    simp only [mem_filter, mem_univ, true_and, Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne hki hka]
    by_cases hji : j = i
    · rw [hji, Equiv.swap_apply_left]
      exact iff_of_true h₁ h₂
    by_cases hja : j = a
    · rw [hja, Equiv.swap_apply_right]
      exact iff_of_true h₂ h₁
    rw [Equiv.swap_apply_of_ne_of_ne hji hja]
  rw [magneticVertex, magneticVertex, heq]

theorem weight_swap (he : Last e i) (ha : Penultimate e i a) (Δ : ℝ) (y : Config 2 n) :
    magneticWeight Δ e y = magneticWeight Δ ((Equiv.swap i a).trans e) y := by
  by_cases hai : a = i
  · subst a
    simp
  obtain ⟨ht,hp⟩ := terminal_swap he ha
  unfold magneticWeight
  rw [← Equiv.prod_comp (Equiv.swap i a)
    (magneticVertex Δ ((Equiv.swap i a).trans e) y)]
  refine prod_congr rfl fun k _ => ?_
  by_cases hki : k = i
  · rw [hki, Equiv.swap_apply_left, terminal_vertex he, terminal_vertex ht]
  by_cases hka : k = a
  · rw [hka, Equiv.swap_apply_right, penultimate_vertex he ha hai, penultimate_vertex ht hp (Ne.symm hai),
      ← Geometry.radius_neg, neg_sub]
  rw [Equiv.swap_apply_of_ne_of_ne hki hka]
  exact before_terminal he ha hki hka Δ y

def order (i a : Fin n) : Equiv.Perm (Fin n) := Classical.choose (terminal i a)

theorem order_last (i a : Fin n) : Last (order i a) i :=
  (Classical.choose_spec (terminal i a)).1

theorem order_penultimate (i a : Fin n) : Penultimate (order i a) i a :=
  (Classical.choose_spec (terminal i a)).2

end Insertion.Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
