module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Adjoint
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Flux divergence and the first descendant inequality

A triple of primary vectors coupled to a rotation eigenvalue s
has divergence square equal to 2(d-s) times the total square.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Action

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Action W} {B : Form W} {d p : ℝ} {x y : W}

variable {s : ℝ} {v : Fin 3 → W}

def coupling (A : Action W) (v : Fin 3 → W) (i : Fin 3) : W := ∑ j, A.M i j (v j)

def divergence (A : Action W) (v : Fin 3 → W) : W := ∑ i, A.P i (v i)

theorem Law.lower_divergence (h : A.Law) (hp : ∀ i, A.Primary d (v i))
    (hs : ∀ i, A.coupling v i = s • v i) (i : Fin 3) :
    A.K i (A.divergence v) = (2*(d-s)) • v i := by
  have hk (j : Fin 3) := (hp j).kill i
  have hd (j : Fin 3) := (hp j).eigen
  simp only [divergence,map_sum,h.kp,hk,map_zero,zero_add,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,hd,← Finset.smul_sum]
  rw [show ∑ j, A.M i j (v j) = s • v i from hs i]
  module

theorem Radial.divergence_square (hb : A.Radial B) (h : A.Law)
    (hp : ∀ i, A.Primary d (v i)) (hs : ∀ i, A.coupling v i = s • v i) :
    B (A.divergence v) (A.divergence v) = 2*(d-s) * ∑ i, B (v i) (v i) := by
  conv_lhs => lhs; arg 2; unfold divergence
  simp only [map_sum,LinearMap.sum_apply,hb.adj,h.lower_divergence hp hs,
    map_smul,smul_eq_mul,Finset.mul_sum]

theorem Radial.coupling_bound (hb : A.Radial B) (h : A.Law)
    (hp : ∀ i, A.Primary d (v i)) (hs : ∀ i, A.coupling v i = s • v i)
    (hv : ∃ i, v i ≠ 0) : s ≤ d := by
  obtain ⟨i,hi⟩ := hv
  have hpos : 0 < ∑ j, B (v j) (v j) :=
    (hb.pos _ hi).trans_le (Finset.single_le_sum (f := fun j => B (v j) (v j))
      (fun j _ => hb.toPositive.nonneg _) (Finset.mem_univ i))
  have hn := hb.toPositive.nonneg (A.divergence v)
  rw [hb.divergence_square h hp hs] at hn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hn hpos) two_pos)

theorem Radial.divergence_zero (hb : A.Radial B) (h : A.Law)
    (hp : ∀ i, A.Primary d (v i)) (hs : ∀ i, A.coupling v i = d • v i) :
    A.divergence v = 0 := by
  apply hb.toPositive.zero
  rw [hb.divergence_square h hp hs,sub_self,mul_zero,zero_mul]


end Action

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
