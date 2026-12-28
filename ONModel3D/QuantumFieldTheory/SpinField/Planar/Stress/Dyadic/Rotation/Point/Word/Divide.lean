module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Vacuum

/-! # Cauchy bounds at one gap and around two central insertions -/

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

variable {a c u v : Letter} {p q : List Letter}

theorem split_two {m n : ℕ} (hn : p.length = m+n+2) :
    ∃ (r : List Letter) (a c : Letter) (s : List Letter),
      p = r ++ a :: c :: s ∧ r.length = m ∧ s.length = n := by
  have hi : (p.drop m).length = n+2 := by rw [List.length_drop]; omega
  have hu : (p.take m).length = m := by rw [List.length_take]; omega
  have he := (List.take_append_drop m p).symm
  generalize p.drop m = l at hi he
  match l with
  | [] => simp at hi
  | [_] => simp at hi
  | a :: c :: s => exact ⟨_, a, c, _, he, hu, by simpa using hi⟩

theorem split_four {m n : ℕ} (hn : p.length = m+n+4) :
    ∃ (r : List Letter) (a u v c : Letter) (s : List Letter),
      p = r ++ a :: u :: v :: c :: s ∧ r.length = m ∧ s.length = n := by
  obtain ⟨r,a,u,s,he,hr,hs⟩ := split_two (m := m) (n := n+2) (by omega : p.length = _)
  match s with
  | [] => simp at hs
  | [_] => simp at hs
  | v :: c :: q => exact ⟨_, a, u, v, c, _, he, hr, by simpa using hs⟩

theorem order_two (hp : Ordered t j γ η (p ++ a :: c :: q)) :
    Ordered t j γ η (p ++ [a]) ∧ Ahead t j γ η a c ∧ Ordered t j γ η (c :: q) := by
  obtain ⟨hl,hr,he⟩ := List.pairwise_append.mp hp
  obtain ⟨ha,hc⟩ := List.pairwise_cons.mp hr
  refine ⟨List.pairwise_append.mpr ⟨hl, by simp, ?_⟩,ha c List.mem_cons_self,hc⟩
  intro u hu v hv
  exact he u hu v (List.mem_cons.mpr (.inl (List.mem_singleton.mp hv)))

theorem order_four (hp : Ordered t j γ η (p ++ a :: u :: v :: c :: q)) :
    Ordered t j γ η (p ++ [a]) ∧ Ahead t j γ η a u ∧ Ahead t j γ η u v ∧
      Ahead t j γ η v c ∧ Ordered t j γ η (c :: q) := by
  obtain ⟨hl,hu,hr⟩ := order_two hp
  obtain ⟨hv,hs⟩ := List.pairwise_cons.mp hr
  obtain ⟨hc,hq⟩ := List.pairwise_cons.mp hs
  exact ⟨hl,hu,hv v List.mem_cons_self,hc c List.mem_cons_self,hq⟩

namespace Frame

variable (P : Frame ν R A t j)

theorem norm_middle (b : ℝ) (p q : List Letter) (a c : Letter) :
    ‖P.reading b (p ++ a :: c :: q)‖ ≤
      ‖star (P.left b p a c) P.L.vac‖ * ‖P.right b q a c P.L.vac‖ := by
  rw [reading, product_cut, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint]
  exact norm_inner_le_norm _ _

theorem norm_first (b : ℝ) (q : List Letter) (a c : Letter) :
    ‖P.reading b (c :: q)‖ ≤ ‖P.right b q a c P.L.vac‖ := by
  have he : star (P.half b a c) P.L.vac = P.L.vac := by
    rw [P.half_star, P.cut.transfer_vac]
  have hh := norm_inner_le_norm (𝕜 := ℂ) P.L.vac (P.right b q a c P.L.vac)
  rw [P.L.vac_norm, one_mul, right, mul_apply_eq_comp,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, he] at hh
  exact hh

def clip (b : ℝ) (a u v c : Letter) :=
  P.half b a u * (P.insert u.1 * (P.forward b u v * (P.insert v.1 * P.half b v c)))

theorem product_clip (b : ℝ) (p q : List Letter) (a u v c : Letter) :
    P.product b (p ++ a :: u :: v :: c :: q) =
      P.left b p a u * (P.clip b a u v c * P.right b q v c) := by
  rw [P.product_append, left, clip, right]
  change P.product b (p ++ [a]) * (P.forward b a u * (P.insert u.1 *
    (P.forward b u v * (P.insert v.1 * (P.forward b v c * P.product b (c :: q)))))) = _
  rw [← P.half_sq b a u, ← P.half_sq b v c]
  simp only [mul_assoc]

theorem norm_step (b : ℝ) (p q : List Letter) (a u v c : Letter) :
    ‖P.reading b (p ++ a :: u :: v :: c :: q)‖ ≤
      ‖star (P.left b p a u) P.L.vac‖ * (‖P.clip b a u v c‖ * ‖P.right b q v c P.L.vac‖) := by
  rw [reading, product_clip, mul_apply_eq_comp, mul_apply_eq_comp,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((P.clip b a u v c).le_opNorm _) (norm_nonneg _))

end Frame


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
