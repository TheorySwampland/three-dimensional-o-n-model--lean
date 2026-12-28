module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Order

/-! # Reflection of words with separated planar projections -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open Filter Set
open scoped Topology

open QFTInfra.Foundation
open Shear (projection Gap Regular)

variable {t j k : Fin 3} {γ η : ℝ} {n : ℕ} {x : Config 2 n}

variable {a b : Letter} {p : List Letter} {z : ℝ}

def reflect (t : Fin 3) (z : ℝ) (a : Letter) : Letter :=
  (a.1, fun i => if i = t then 2*z - a.2 t else a.2 i)

def reflected (t : Fin 3) (z : ℝ) (p : List Letter) :=
  p.reverse.map (reflect t z)

@[simp] theorem reflect_first (t : Fin 3) (z : ℝ) (a : Letter) :
    (reflect t z a).2 t = 2*z - a.2 t := ite_eq_left rfl

theorem reflect_second (h : t ≠ j) (z : ℝ) (a : Letter) :
    (reflect t z a).2 j = a.2 j := ite_eq_right h.symm

@[simp] theorem reflect_twice (t : Fin 3) (z : ℝ) (a : Letter) :
    reflect t z (reflect t z a) = a := by
  refine Prod.ext rfl ?_
  funext i
  by_cases h : i = t
  · rw [h, reflect_first, reflect_first, sub_sub_cancel]
  · rw [reflect_second (Ne.symm h), reflect_second (Ne.symm h)]

@[simp] theorem reflected_length (t : Fin 3) (z : ℝ) (p : List Letter) :
    (reflected t z p).length = p.length := by simp [reflected]

@[simp] theorem reflected_twice (t : Fin 3) (z : ℝ) (p : List Letter) :
    reflected t z (reflected t z p) = p := by
  simp [reflected, List.map_reverse, Function.comp_def]

theorem Ahead.mirror (hh : Ahead t j γ η a b) (z : ℝ) :
    Ahead t j γ η (reflect t z b) (reflect t z a) := by
  have ht : (reflect t z a).2 t - (reflect t z b).2 t = b.2 t - a.2 t := by
    rw [reflect_first, reflect_first]
    ring
  have he : projection t j ((reflect t z a).2 - (reflect t z b).2) =
      projection t j (b.2 - a.2) := by
    simp only [projection, Shear.length, Pi.sub_apply, ht]
    by_cases h : t = j
    · subst j; rw [ht]
    rw [reflect_second h, reflect_second h, sub_sq_comm (a.2 j) (b.2 j)]
  exact ⟨sub_pos.mp ((sub_pos.mpr hh.time).trans_eq ht.symm), hh.far.trans he.ge,
    by rw [he, ht]; exact hh.regular⟩

theorem mirror_ordered (hp : Ordered t j γ η p) (z : ℝ) :
    Ordered t j γ η (reflected t z p) :=
  List.pairwise_map.mpr (List.pairwise_reverse.mpr
    (hp.imp fun hh => hh.mirror z))

theorem pair_regular (hp : Ordered t j γ η p) (ha : a ∈ p) (hb : b ∈ p) :
    γ * projection t j (b.2 - a.2) ≤ |b.2 t - a.2 t| := by
  let R (u v : Letter) := γ * projection t j (v.2 - u.2) ≤ |v.2 t-u.2 t|
  refine List.Pairwise.forall_of_forall_of_flip (R := R) (l := p) ?_ ?_ ?_ ha hb
  · intro u _
    simp [R, projection, Shear.length]
  · exact hp.imp fun h => h.regular.trans (le_abs_self _)
  · refine hp.imp fun {u v} h => ?_
    change γ * projection t j (u.2 - v.2) ≤ |u.2 t - v.2 t|
    rw [projection_swap, abs_sub_comm]
    exact h.regular.trans (le_abs_self _)

private theorem increase_time {u v w : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1)
    (hu : γ * Shear.length u w ≤ |u|) (hv : |u| ≤ v) :
    γ * Shear.length v w ≤ v := by
  have hp := pow_le_pow_left₀ (mul_nonneg hg.le (Shear.length_nonneg ..)) hu 2
  rw [mul_pow, Shear.length_sq, sq_abs] at hp
  have hq := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at hq
  apply le_of_sq_le_sq _ ((abs_nonneg _).trans hv)
  rw [mul_pow, Shear.length_sq]
  linarith only [hp, hq, mul_le_mul_of_nonneg_left hq
    (sub_nonneg.mpr (pow_le_one₀ hg.le hg' (n := 2)))]

theorem ordered_mono (hp : Ordered t j γ η p) {r : ℝ} (hr : r ≤ η) :
    Ordered t j γ r p :=
  hp.imp fun h => ⟨h.time, hr.trans h.far, h.regular⟩

theorem left_reflection (hp : Ordered t j γ η p) (h : t ≠ j)
    (hg : 0 < γ) (hg' : γ ≤ 1) (he : 0 < η)
    (hz : ∀ a ∈ p, γ * η ≤ 2 * (z - a.2 t)) :
    Ordered t j γ (γ*η) (p ++ reflected t z p) := by
  have hl := ordered_mono hp (mul_le_of_le_one_left he.le hg')
  refine List.pairwise_append.mpr ⟨hl, mirror_ordered hl z, ?_⟩
  intro a ha v hv
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
  have hb' := List.mem_reverse.mp hb
  have hpos := mul_pos hg he
  have h₁ := hz a ha
  have h₂ := hz b hb'
  have hu : γ * η ≤ (reflect t z b).2 t - a.2 t := by
    rw [reflect_first]
    linarith only [h₁, h₂]
  have hv : |b.2 t - a.2 t| ≤ (reflect t z b).2 t - a.2 t := by
    rw [reflect_first, abs_le]
    constructor <;> linarith only [h₁, h₂, hpos]
  refine ⟨sub_pos.mp (hpos.trans_le hu), ?_, ?_⟩
  · exact hu.trans ((le_abs_self _).trans
      (Shear.projection_first t j ((reflect t z b).2 - a.2)))
  change γ * Shear.length ((reflect t z b).2 t - a.2 t)
    ((reflect t z b).2 j - a.2 j) ≤ _
  rw [reflect_second h]
  exact increase_time hg hg' (pair_regular hp ha hb') hv

theorem right_reflection (hp : Ordered t j γ η p) (h : t ≠ j)
    (hg : 0 < γ) (hg' : γ ≤ 1) (he : 0 < η)
    (hz : ∀ a ∈ p, γ * η ≤ 2 * (a.2 t - z)) :
    Ordered t j γ (γ*η) (reflected t z p ++ p) := by
  have hl : ∀ a ∈ reflected t z p, γ * η ≤ 2 * (z - a.2 t) := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    rw [reflect_first]
    linarith only [hz u (List.mem_reverse.mp hu)]
  simpa only [reflected_twice] using left_reflection (mirror_ordered hp z) h hg hg' he hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
