module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Angular.Reflection

/-!
# Cost of reflecting a subword

Reflection can reduce the guaranteed planar separation by a factor
of the angular margin. After inclusion of the weight this costs only
a quadratic term in the logarithm.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open Filter Set
open scoped Topology

open QFTInfra.Foundation
open Grid (Law)
open Shear (projection Gap Regular gamma)
open Real (exp)
open scoped InnerProductSpace ComplexConjugate CStarAlgebra

variable {ν : Law} {R A B N γ η b : ℝ} {t j k : Fin 3} {n : ℕ}

variable {d : ℕ} {s L : ℝ} {P : Frames ν R A} {p q : List Letter}

theorem margin_pos (hN : 2000 ≤ N) : 0 < gamma N := by
  have hp : 0 < N := by linarith only [hN]
  unfold gamma
  positivity

theorem margin_unit (hN : 2000 ≤ N) : gamma N ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hN]))

theorem weight_eq (d : ℕ) (η : ℝ) : weight d η = η^(16*(2*d)) := by
  rw [weight, show (32:ℕ)*d = 16*(2*d) by omega]

theorem norm_weighted (P : Frames ν R A) (h : t ≠ j) (l : Fin (2*d) → Fin 2)
    (x : Config 2 (2*d)) (s : ℝ) (hη : 0 < η) :
    ‖weighted (signal P) d t j l x s η‖ =
      weight d η * ‖(P t j h).reading s (ordered t l x)‖ := by
  rw [weighted, signal_eq P h, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by unfold weight; positivity)]

theorem Cost.reading (hc : Cost (signal P) N d b L) (h : t ≠ j)
    (hs : |s| = b) (he : 0 < η) (hu : η ≤ 1)
    (hn : p.length = 2*d) (hp : Ordered t j (gamma N) η p) :
    weight d η * ‖(P t j h).reading s p‖ ≤ exp L := by
  obtain ⟨l, x, rfl, hx, hy⟩ := coordinates_of_ordered hn hp
  rw [← norm_weighted P h l x s he]
  exact hc t j l x s η hs ⟨h, he, hu, hx, hy⟩

theorem inverse_margin (hN : 2000 ≤ N) (hd : (d:ℝ) ≤ N) :
    (N^120)^(32*d) ≤ exp (3840*N^2) := by
  have hn : 0 < N := by linarith only [hN]
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hn)
      (Nat.cast_nonneg (α := ℝ) d), mul_le_mul_of_nonneg_right hd hn.le,
    Nat.cast_nonneg (α := ℝ) d]

theorem Cost.mirror (hc : Cost (signal P) N d b L)
    (hN : 2000 ≤ N) (hd : (d:ℝ) ≤ N) (h : t ≠ j)
    (hs : |s| = b) (he : 0 < η) (hu : η ≤ 1)
    (hn : p.length = 2*d) (hp : Ordered t j (gamma N) (gamma N * η) p)
    {u : ℝ} (hu' : u^2 = ‖(P t j h).reading s p‖) :
    η^(16*d) * u ≤ exp ((L + 3840*N^2)/2) := by
  have hx := hc.reading h hs (mul_pos (margin_pos hN) he)
    ((mul_le_of_le_one_left he.le (margin_unit hN)).trans hu) hn hp
  have hR : 0 < N := by linarith only [hN]
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [mul_pow, hu', ← pow_mul, ← Real.exp_natCast_mul, Nat.cast_two,
    show (2:ℝ) * ((L+3840*N^2)/2) = L+3840*N^2 by ring, Real.exp_add]
  refine le_trans ?_ (mul_le_mul hx (inverse_margin hN hd)
      (by positivity) (Real.exp_pos _).le)
  rw [mul_right_comm (weight d (gamma N * η)), weight, ← mul_pow, gamma, mul_right_comm _ η, inv_mul_cancel₀
    (by positivity), one_mul, show 16*d*2 = 32*d by omega]

variable {a c : Letter}

theorem Cost.left (hc : Cost (signal P) N d b L)
    (hN : 2000 ≤ N) (hd : (d:ℝ) ≤ N) (h : t ≠ j)
    (hs : |s| = b) (he : 0 < η) (hu : η ≤ 1)
    (hn : p.length + 1 = d) (hp : Ordered t j (gamma N) η (p ++ [a]))
    (ha : gamma N*η ≤ c.2 t - a.2 t) :
    let F := P t j h
    η^(16*d) * ‖star (F.left s p a c) F.L.vac‖ ≤ exp ((L + 3840*N^2)/2) := by
  intro F
  have hz (v : Letter) (hv : v ∈ p ++ [a]) :
      gamma N * η ≤ 2*(Frame.center t a c - v.2 t) := by
    unfold Frame.center
    rcases List.mem_append.mp hv with h₁ | h₁
    · linarith only [ha, ((List.pairwise_append.mp hp).2.2 v h₁ a (by simp)).time]
    · rw [List.mem_singleton.mp h₁]; linarith only [ha]
  exact hc.mirror hN hd h hs he hu (by simp; omega)
    (left_reflection hp h (margin_pos hN) (margin_unit hN) he hz) (F.left_norm_sq s p a c)

theorem Cost.right (hc : Cost (signal P) N d b L)
    (hN : 2000 ≤ N) (hd : (d:ℝ) ≤ N) (h : t ≠ j)
    (hs : |s| = b) (he : 0 < η) (hu : η ≤ 1)
    (hn : q.length + 1 = d) (hq : Ordered t j (gamma N) η (c :: q))
    (ha : gamma N*η ≤ c.2 t - a.2 t) :
    let F := P t j h
    η^(16*d) * ‖F.right s q a c F.L.vac‖ ≤ exp ((L + 3840*N^2)/2) := by
  intro F
  have hz (v : Letter) (hv : v ∈ c :: q) :
      gamma N * η ≤ 2*(v.2 t - Frame.center t a c) := by
    unfold Frame.center
    rcases List.mem_cons.mp hv with rfl | h₁
    · linarith only [ha]
    · linarith only [ha, ((List.pairwise_cons.mp hq).1 v h₁).time]
  exact hc.mirror hN hd h hs he hu (by simp; omega)
    (right_reflection hq h (margin_pos hN) (margin_unit hN) he hz) (F.right_norm_sq s q a c)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
