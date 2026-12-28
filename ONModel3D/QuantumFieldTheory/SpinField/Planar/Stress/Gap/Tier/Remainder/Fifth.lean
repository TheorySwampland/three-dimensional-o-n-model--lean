module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Cycle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Half
public import Mathlib.Tactic.IntervalCases

/-! # The axial annihilating polynomial for flux spin two -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open Grading (Action Form)

namespace Coordinate

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {B : Form E} {V : Submodule ℝ E}
    {x : E} {t : ℝ}

theorem weight_two (h : A.Law) (hb : A.Radial B) (hw : A.Weight 6 t) :
    t = 0 ∨ t = 1 ∨ t = -1 ∨ t = 2 ∨ t = -2 := by
  obtain ⟨n,hn,he⟩ := hw.top hb h
  have hz : t+n = 2 := by
    have hf : (t+n-2)*(t+n+3) = 0 := by linarith only [he]
    rcases mul_eq_zero.mp hf with h₁|h₁
    · linarith
    · exfalso
      nlinarith [hn.bound hb h]
  have h4 : n ≤ 4 := by
    by_contra! h'
    have hh : 5 ≤ (n:ℝ) := by exact_mod_cast (show 5 ≤ n by omega)
    nlinarith [hw.bound hb h]
  interval_cases n <;> norm_num at hz <;> solve
    | exact .inl (by linarith)
    | exact .inr (.inl (by linarith))
    | exact .inr (.inr (.inl (by linarith)))
    | exact .inr (.inr (.inr (.inl (by linarith))))
    | exact .inr (.inr (.inr (.inr (by linarith))))

def fifthMap (T : Module.End ℝ E) : Module.End ℝ E :=
  T^5 + (5:ℝ) • T^3 + (4:ℝ) • T

theorem fifth_apply (T : Module.End ℝ E) (y : E) :
    fifthMap T y = T (T (T (T (T y)))) + (5:ℝ) • T (T (T y)) + (4:ℝ) • T y := by
  simp only [fifthMap, LinearMap.add_apply, LinearMap.smul_apply]
  rfl

theorem fifth_last (h : A.Law) (hb : A.Radial B) [FiniteDimensional ℝ V]
    (hv : ∀ y ∈ V, A.T 2 y ∈ V) (hx : x ∈ V) (hs : A.casimir x = (6:ℝ) • x) :
    Fifth (A.T 2) x := by
  unfold Fifth
  rw [← fifth_apply]
  refine annihilate hb h hv ?_ ?_ ?_ ?_ ?_ hx hs
  · intro y hy
    rw [fifth_apply]
    exact V.add_mem (V.add_mem (hv _ (hv _ (hv _ (hv _ (hv _ hy)))))
      (V.smul_mem _ (hv _ (hv _ (hv _ hy))))) (V.smul_mem _ (hv _ hy))
  · intro y
    simp only [fifth_apply,map_add,map_smul]
  · intro y
    rw [fifth_apply, fifth_apply, ← Grading.Action.casimirMap_apply]
    simp only [map_add,map_smul,Grading.Action.casimirMap_apply,h.casimir_T]
  · intro y z hz
    rw [fifth_apply]
    have he : B y (fifthMap (A.T 2) z) = 0 := by rw [hz,map_zero]
    simp only [fifth_apply,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,hb.skew h] at he ⊢
    linarith
  · intro w u v hp
    have hq := hp.square
    rw [fifth_apply]
    rcases weight_two h hb ⟨u,v,hp⟩ with rfl|rfl|rfl|rfl|rfl <;>
      simp only [hq,map_neg,map_smul] <;> rw [hp.first] <;> module

theorem fifth (h : A.Law) (hb : A.Radial B) [FiniteDimensional ℝ V]
    (hv : ∀ i y, y ∈ V → A.T i y ∈ V)
    (hx : x ∈ V) (hs : A.Spin 4 x) (i : Fin 3) : Fifth (A.T i) x := by
  rw [← last_axis A i]
  refine fifth_last (law h i) (radial hb i)
    (fun y hy => by rw [last_axis]; exact hv _ y hy) hx ?_
  rw [casimir]
  unfold Grading.Action.Spin at hs
  norm_num at hs
  exact hs

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
