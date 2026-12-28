module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Cycle
public import Mathlib.Tactic.IntervalCases

/-! # The remaining half-integral rotation polynomial

The top of the real ladder and the top of its reverse locate every
weight between the endpoints with integral spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open Grading (Action Form)

namespace Coordinate

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {B : Form E} {V : Submodule ℝ E}
    {x : E} {t ℓ : ℝ}

theorem endpoint (h : A.Law) (hb : A.Radial B) (hw : A.Weight (ℓ*(ℓ+1)) t)
    (hl : 0 ≤ ℓ) : ∃ n : ℕ, t+n = ℓ := by
  obtain ⟨n,hn,he⟩ := hw.top hb h
  have hf : (t+n-ℓ)*(t+n+ℓ+1) = 0 := by linarith only [he]
  refine ⟨n,?_⟩
  rcases mul_eq_zero.mp hf with h₁|h₁
  · linarith
  · have ht : t+n = -(ℓ+1) := by linarith
    have hu := hn.bound hb h
    rw [ht] at hu
    nlinarith

theorem weight_three (h : A.Law) (hb : A.Radial B) (hw : A.Weight (15/4) t) :
    t = 3/2 ∨ t = 1/2 ∨ t = -1/2 ∨ t = -3/2 := by
  rw [show (15:ℝ)/4 = (3/2)*(3/2+1) by norm_num] at hw
  obtain ⟨n,hn⟩ := endpoint h hb hw (by norm_num)
  obtain ⟨k,hk⟩ := endpoint h hb hw.neg (by norm_num)
  have hn' : (n:ℝ) ≤ 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hn'' : n ≤ 3 := by exact_mod_cast hn'
  interval_cases n <;> norm_num at hn <;> solve
    | exact .inl (by linarith)
    | exact .inr (.inl (by linarith))
    | exact .inr (.inr (.inl (by linarith)))
    | exact .inr (.inr (.inr (by linarith)))

def Fourth (T : Module.End ℝ E) (x : E) : Prop :=
  T (T (T (T x))) + (5/2:ℝ) • T (T x) + (9/16:ℝ) • x = 0

theorem fourth_last (h : A.Law) (hb : A.Radial B) [FiniteDimensional ℝ V]
    (hv : ∀ y ∈ V, A.T 2 y ∈ V) (hx : x ∈ V) (hs : A.casimir x = (15/4:ℝ) • x) :
    Fourth (A.T 2) x := by
  let D : Module.End ℝ E := (A.T 2)^4 + (5/2:ℝ) • (A.T 2)^2 + (9/16:ℝ) • 1
  have hd (z : E) : D z = A.T 2 (A.T 2 (A.T 2 (A.T 2 z))) +
      (5/2:ℝ) • A.T 2 (A.T 2 z) + (9/16:ℝ) • z := rfl
  unfold Fourth
  rw [← hd]
  refine annihilate hb h hv ?_ ?_ ?_ ?_ ?_ hx hs
  · intro y hy
    rw [hd]
    exact V.add_mem (V.add_mem (hv _ (hv _ (hv _ (hv _ hy))))
      (V.smul_mem _ (hv _ (hv _ hy)))) (V.smul_mem _ hy)
  · intro y
    simp only [hd,map_add,map_smul]
  · intro y
    rw [hd,hd,← Grading.Action.casimirMap_apply]
    simp only [map_add,map_smul,Grading.Action.casimirMap_apply,h.casimir_T]
  · intro y z hz
    have he : B y (D z) = 0 := by rw [hz,map_zero]
    simp only [hd,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,hb.skew h] at he ⊢
    linarith
  · intro w u v hp
    rw [hd]
    have hq := hp.square
    rcases weight_three h hb ⟨u,v,hp⟩ with rfl|rfl|rfl|rfl <;>
      simp only [hq,map_neg,map_smul] <;> module

theorem fourth (h : A.Law) (hb : A.Radial B) [FiniteDimensional ℝ V]
    (hv : ∀ i y, y ∈ V → A.T i y ∈ V)
    (hx : x ∈ V) (hs : A.Spin 3 x) (i : Fin 3) : Fourth (A.T i) x := by
  rw [← last_axis A i]
  refine fourth_last (law h i) (radial hb i)
    (fun y hy => by rw [last_axis]; exact hv _ y hy) hx ?_
  rw [casimir]
  unfold Grading.Action.Spin at hs
  norm_num at hs ⊢
  exact hs

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
