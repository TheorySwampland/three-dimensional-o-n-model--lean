module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Statement
import Mathlib.Tactic.Ring

/-! The bonds touching a finite region as a graph on the region. Every inner bond
is counted from both ends, and a crossing bond acts as a field at its inner end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Directional (adjacent mem_adjacent adjacent_symm)

/-- The six neighbours in the three coordinate directions. -/
theorem sum_adjacent (x : Site) (f : Site → ℝ) :
    ∑ y ∈ adjacent x, f y = ∑ i : Fin 3, (f (x + Pi.single i 1) + f (x - Pi.single i 1)) := by
  have h1 : Function.Injective fun i : Fin 3 => x + (Pi.single i 1 : Site) := fun i j h => by
    by_contra hn
    have := congrFun (add_left_cancel h) i
    simp [hn] at this
  have h2 : Function.Injective fun i : Fin 3 => x - (Pi.single i 1 : Site) := fun i j h => by
    by_contra hn
    have := congrFun (sub_right_injective h) i
    simp [hn] at this
  have hd : Disjoint (Finset.univ.image fun i : Fin 3 => x + (Pi.single i 1 : Site))
      (Finset.univ.image fun i : Fin 3 => x - (Pi.single i 1 : Site)) := by
    refine Finset.disjoint_left.mpr fun y hy hz => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp hz
    have h' := congrFun h i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same] at h'
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same] at h'
      omega
    · simp only [Pi.single_eq_of_ne hij] at h'
      omega
  rw [adjacent, Finset.sum_union hd, Finset.sum_image fun _ _ _ _ h => h1 h,
    Finset.sum_image fun _ _ _ _ h => h2 h, Finset.sum_add_distrib]

/-- The bonds touching a region, for a symmetric interaction. -/
theorem sum_incident (Λ : Finset Site) {g : Site → Site → ℝ} (hg : ∀ x y, g x y = g y x) :
    ∑ e ∈ incidentBonds Λ, g e.1 (target e) =
      (∑ x ∈ Λ, ∑ y ∈ adjacent x with y ∈ Λ, g x y) / 2 +
        ∑ x ∈ Λ, ∑ y ∈ adjacent x \ Λ, g x y := by
  let w (x y : Site) : ℝ := (if y ∈ Λ then 1/2 else 1) * g x y
  have h1 (x : Site) : (∑ y ∈ adjacent x with y ∈ Λ, g x y) / 2 + ∑ y ∈ adjacent x \ Λ, g x y =
      ∑ y ∈ adjacent x, w x y := by
    rw [← Finset.sum_filter_add_sum_filter_not (adjacent x) (· ∈ Λ) (w x), Finset.sum_div,
      Finset.sdiff_eq_filter]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y hy => ?_)
      (Finset.sum_congr rfl fun y hy => ?_)
    · simp only [w, (Finset.mem_filter.mp hy).2, ite_true]
      ring
    · simp only [w, (Finset.mem_filter.mp hy).2, ite_false, one_mul]
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  simp only [h1, sum_adjacent, Finset.sum_add_distrib]
  have h2 : ∑ x ∈ Λ, ∑ i : Fin 3, w x (x + Pi.single i 1) =
      ∑ e ∈ incidentBonds Λ, if e.1 ∈ Λ then w e.1 (target e) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_product']
    refine Finset.sum_congr ?_ fun e _ => rfl
    ext e
    simp only [Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_filter, mem_incident]
    tauto
  have h3 : ∑ x ∈ Λ, ∑ i : Fin 3, w x (x - Pi.single i 1) =
      ∑ e ∈ incidentBonds Λ, if target e ∈ Λ then w (target e) e.1 else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_product']
    refine Finset.sum_nbij' (fun e => (e.1 - Pi.single e.2 1, e.2)) (fun e => (target e, e.2))
      (fun e he => ?_) (fun e he => ?_) (fun e _ => ?_) (fun e _ => ?_) fun e _ => ?_
    · have h : target (e.1 - Pi.single e.2 1, e.2) = e.1 := sub_add_cancel _ _
      rw [Finset.mem_filter, mem_incident, h]
      exact ⟨.inr (Finset.mem_product.mp he).1, (Finset.mem_product.mp he).1⟩
    · exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he).2, Finset.mem_univ _⟩
    · exact Prod.ext (sub_add_cancel _ _) rfl
    · exact Prod.ext (add_sub_cancel_right _ _) rfl
    · have h : target (e.1 - Pi.single e.2 1, e.2) = e.1 := sub_add_cancel _ _
      rw [h]
  rw [h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases ha : e.1 ∈ Λ <;> by_cases hb : target e ∈ Λ
  · simp only [ha, hb, ite_true, w, hg (target e) e.1]
    ring
  · simp [ha, hb, w]
  · simp [ha, hb, w, hg (target e) e.1]
  · exact ((mem_incident.mp he).elim ha hb).elim

theorem coupling_symm (β : ℝ) (x y : Site) : coupling β x y = coupling β y x := by
  unfold coupling
  exact if_congr ⟨adjacent_symm, adjacent_symm⟩ rfl rfl

theorem coupling_nonneg {β : ℝ} (hβ : 0 ≤ β) (x y : Site) : 0 ≤ coupling β x y :=
  ite_nonneg hβ le_rfl

/-- The neighbours inside a region through the coupling matrix. -/
theorem sum_coupling (β : ℝ) (Λ : Finset Site) (x : Site) (f : Site → ℝ) :
    ∑ y : ↥Λ, coupling β x y.val * f y.val = β * ∑ y ∈ adjacent x with y ∈ Λ, f y := by
  rw [Finset.sum_coe_sort Λ fun y => coupling β x y * f y, Finset.mul_sum]
  simp only [coupling, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [Finset.mem_filter]
  tauto

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
