module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Cycle
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination

/-! # Axial polynomial identities for spins one and one half -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open Grading (Action Form)

namespace Coordinate

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {B : Form E} {V : Submodule ℝ E}
    {x : E} {t : ℝ}

theorem weight_vector (h : A.Law) (hb : A.Radial B) (hw : A.Weight 2 t) :
    t = 0 ∨ t = 1 ∨ t = -1 := by
  obtain ⟨n,hn,he⟩ := hw.top hb h
  have hz : t+n = 1 := by
    have hf : (t+n-1)*(t+n+2) = 0 := by linarith only [he]
    rcases mul_eq_zero.mp hf with h₁|h₁
    · linarith
    · exfalso
      nlinarith [hn.bound hb h]
  have h₂ : n ≤ 2 := by
    by_contra! h'
    have hh : 3 ≤ (n:ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
    nlinarith [hw.bound hb h]
  interval_cases n <;> norm_num at hz <;> solve
    | exact .inl (by linarith)
    | exact .inr (.inl (by linarith))
    | exact .inr (.inr (by linarith))

theorem weight_spinor (h : A.Law) (hb : A.Radial B) (hw : A.Weight (3/4) t) :
    t = 1/2 ∨ t = -1/2 := by
  obtain ⟨n,hn,he⟩ := hw.top hb h
  have hz : t+n = 1/2 := by
    have hf : (t+n-1/2)*(t+n+3/2) = 0 := by linarith only [he]
    rcases mul_eq_zero.mp hf with h₁|h₁
    · linarith
    · exfalso
      nlinarith [hn.bound hb h]
  have h₁ : n ≤ 1 := by
    by_contra! h'
    have hh : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    nlinarith [hw.bound hb h]
  interval_cases n <;> norm_num at hz <;> solve
    | exact .inl (by linarith)
    | exact .inr (by linarith)

theorem vector_last (h : A.Law) (hb : A.Radial B) [FiniteDimensional ℝ V]
    (hv : ∀ y ∈ V, A.T 2 y ∈ V) (hx : x ∈ V) (hs : A.casimir x = (2:ℝ) • x) :
    A.T 2 (A.T 2 (A.T 2 x)) = -A.T 2 x := by
  let D := (A.T 2)^3 + A.T 2
  have hd (z : E) : D z = A.T 2 (A.T 2 (A.T 2 z)) + A.T 2 z := rfl
  rw [← add_eq_zero_iff_eq_neg, ← hd]
  refine annihilate hb h hv ?_ ?_ ?_ ?_ ?_ hx hs
  · intro y hy
    rw [hd]
    exact V.add_mem (hv _ (hv _ (hv _ hy))) (hv _ hy)
  · intro y
    simp only [hd,map_add]
  · intro y
    rw [hd,hd,← Grading.Action.casimirMap_apply]
    simp only [map_add,Grading.Action.casimirMap_apply,h.casimir_T]
  · intro y z hz
    have he : B y (D z) = 0 := by rw [hz,map_zero]
    simp only [hd,map_add,LinearMap.add_apply,hb.skew h] at he ⊢
    linarith
  · intro w u v hp
    rw [hd,hp.square,map_neg,map_smul,hp.first]
    rcases weight_vector h hb ⟨u,v,hp⟩ with rfl|rfl|rfl <;> module

theorem spinor_last (h : A.Law) (hb : A.Radial B) [FiniteDimensional ℝ V]
    (hv : ∀ y ∈ V, A.T 2 y ∈ V) (hx : x ∈ V) (hs : A.casimir x = (3/4:ℝ) • x) :
    A.T 2 (A.T 2 x) = -((1/4:ℝ) • x) := by
  let D : Module.End ℝ E := (A.T 2)^2 + (1/4:ℝ) • 1
  have hd (z : E) : D z = A.T 2 (A.T 2 z) + (1/4:ℝ) • z := rfl
  rw [← add_eq_zero_iff_eq_neg, ← hd]
  refine annihilate hb h hv ?_ ?_ ?_ ?_ ?_ hx hs
  · intro y hy
    rw [hd]
    exact V.add_mem (hv _ (hv _ hy)) (V.smul_mem _ hy)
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
    rw [hd,hp.square]
    rcases weight_spinor h hb ⟨u,v,hp⟩ with rfl|rfl <;> module

theorem vector_axis (h : A.Law) (hb : A.Radial B) [FiniteDimensional ℝ V]
    (hv : ∀ i y, y ∈ V → A.T i y ∈ V)
    (hx : x ∈ V) (hs : A.Spin 2 x) (i : Fin 3) :
    A.T i (A.T i (A.T i x)) = -A.T i x := by
  rw [← last_axis A i]
  refine vector_last (law h i) (radial hb i)
    (fun y hy => by rw [last_axis]; exact hv _ y hy) hx ?_
  rw [casimir]
  unfold Grading.Action.Spin at hs
  norm_num at hs
  exact hs

theorem spinor_axis (h : A.Law) (hb : A.Radial B) [FiniteDimensional ℝ V]
    (hv : ∀ i y, y ∈ V → A.T i y ∈ V)
    (hx : x ∈ V) (hs : A.Spin 1 x) (i : Fin 3) :
    A.T i (A.T i x) = -((1/4:ℝ) • x) := by
  rw [← last_axis A i]
  refine spinor_last (law h i) (radial hb i)
    (fun y hy => by rw [last_axis]; exact hv _ y hy) hx ?_
  rw [casimir]
  unfold Grading.Action.Spin at hs
  norm_num at hs
  exact hs

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
