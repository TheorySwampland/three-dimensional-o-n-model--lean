module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Plane
import Mathlib.Tactic.Module

/-!
# Translation velocities in the inverse two-point chart

At unit separation on the last coordinate axis the inverse chart has
infinitesimal action exp(−K₂). Its conjugation of Pᵢ terminates after
the second commutator. No geometric inversion of the unknown insertion
is used.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

open Grading

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {A : Grading.Action W}
    {X Y Z T : Module.End ℝ W} {d : ℝ} {x : W}

theorem reverse_bracket (h : Shift.Bracket T X Y Z) :
    Shift.Bracket (-T) X (-Y) Z := by
  constructor
  · intro x
    rw [LinearMap.neg_apply,LinearMap.neg_apply,LinearMap.neg_apply,h.first,map_neg]
    module
  · intro x
    simp only [LinearMap.neg_apply,map_neg,h.second,neg_neg]
  · intro x
    simp only [LinearMap.neg_apply,h.third,map_neg]

theorem reverse_nil (h : Shift.Nil T) : Shift.Nil (-T) := by
  intro x
  obtain ⟨n,hn⟩ := h x
  exact ⟨n,by rw [neg_pow,mul_apply_eq_comp,hn,map_zero]⟩

def frame (hn : Shift.Nil (A.K 2)) : Module.End ℝ W := Shift.exp (reverse_nil hn)

def velocity (A : Grading.Action W) (i : Fin 3) : Module.End ℝ W :=
  if i = 2 then A.P 2 - (2 : ℝ) • A.D + A.K 2
  else A.P i + (2 : ℝ) • A.M 2 i - A.K i

theorem frame_primary (hn : Shift.Nil (A.K 2)) (hp : A.Primary d x) :
    frame hn x = x :=
  Shift.exp_fixed _ (by rw [LinearMap.neg_apply,hp.kill,neg_zero])

theorem frame_velocity (h : A.Law) (hn : Shift.Nil (A.K 2)) (i : Fin 3) (y : W) :
    velocity A i (frame hn y) = frame hn (A.P i y) := by
  by_cases hi : i = 2
  · subst i
    rw [velocity,ite_eq_left rfl,frame,(reverse_bracket h.normal_bracket).conjugate]
    simp only [LinearMap.add_apply,LinearMap.neg_apply,sub_eq_add_neg]
  rw [velocity,ite_eq_right hi,frame,(reverse_bracket (h.tangent_bracket hi)).conjugate]
  simp only [LinearMap.add_apply,LinearMap.neg_apply,LinearMap.smul_apply,
    neg_smul,neg_neg,sub_eq_add_neg]

theorem velocity_laplace (h : A.Law) (hn : Shift.Nil (A.K 2)) (hp : A.Primary d x)
    (hl : A.laplace x = 0) :
    ∑ i, velocity A i (velocity A i x) = 0 := by
  calc
    _ = ∑ i, frame hn (A.P i (A.P i x)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← frame_velocity h hn,← frame_velocity h hn,frame_primary hn hp]
    _ = 0 := by rw [← map_sum,show ∑ i, A.P i (A.P i x) = 0 from hl,map_zero]

theorem velocity_ward (h : A.Law) (hn : Shift.Nil (A.K 2))
    {F : Space → W →ₗ[ℝ] ℝ} {S : Finset Space}
    (hf : ∀ t ∉ S, ∀ (i : Fin 3) (v : W),
      HasDerivAt (fun r : ℝ => F (t + r • basis i) v) (-F t (velocity A i v)) 0) :
    Ward A S (fun t => (F t).comp (frame hn)) :=
  ward_of_frame _ _ (frame_velocity h hn) hf


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
