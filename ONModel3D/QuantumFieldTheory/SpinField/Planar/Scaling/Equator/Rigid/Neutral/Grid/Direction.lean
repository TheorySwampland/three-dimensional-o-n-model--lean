module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Scale
public import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Reflect a coordinate unit vector in a plane with rational normal.
Such images are dense in the unit sphere and have rational entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid

open Critical Critical.Interaction Filter
open QFTInfra.Foundation (Point)
open scoped Topology

def scalars : Subfield ℝ := (Rat.castHom ℝ).fieldRange

def Simple (x : Point 2) : Prop := ∀ i, x i ∈ scalars

def pole : Point 2 := Pi.single 0 1

def square (x : Point 2) := ∑ i, x i ^ 2

def reflect (x : Point 2) := pole - (2*x 0 / square x) • x

theorem pole_simple : Simple pole := by
  intro i
  by_cases hi : i = 0 <;> simp [pole, hi]

theorem Simple.scale {x : Point 2} (h : Simple x) {r : ℝ} (hr : r ∈ scalars) :
    Simple (r • x) := fun i => scalars.mul_mem hr (h i)

theorem Simple.square_mem {x : Point 2} (h : Simple x) : square x ∈ scalars :=
  scalars.sum_mem fun i _ => scalars.pow_mem (h i) _

theorem Simple.image {x : Point 2} (h : Simple x) : Simple (reflect x) := by
  have ht : (2:ℝ) ∈ scalars := by norm_num
  have hw := h.scale (scalars.div_mem (scalars.mul_mem ht (h 0)) h.square_mem)
  exact fun i => scalars.sub_mem (pole_simple i) (hw i)

theorem reflection_unit (x : Point 2) : radius (reflect x) = 1 := by
  suffices he : square (reflect x) = 1 by
    change Real.sqrt (square (reflect x)) = 1
    rw [he, Real.sqrt_one]
  have ha (c : ℝ) : square (pole - c • x) = 1 - 2 * c * x 0 + c^2 * square x := by
    simp [square, pole, Pi.single_apply, Fin.sum_univ_succ]
    ring
  rw [reflect, ha]
  by_cases hz : square x = 0
  · simp [hz]
  field_simp
  ring

theorem approximate {x : Point 2} (hx : radius x = 1) :
    ∃ v : ℕ → Point 2, Tendsto v atTop (𝓝 x) ∧ ∀ j, Simple (v j) ∧ radius (v j) = 1 := by
  by_cases he : x = pole
  · subst x
    exact ⟨fun _ => pole, tendsto_const_nhds, fun _ => ⟨pole_simple, hx⟩⟩
  let y := pole - x
  have hp : 0 < square y := by
    have h := Collision.radius_pos (sub_ne_zero.mpr (Ne.symm he))
    exact Real.sqrt_pos.mp h
  have hy : reflect y = x := by
    have hs : square x = 1 := by
      unfold square
      rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      change radius x ^ 2 = _
      rw [hx, one_pow]
    have hd : square y = 2 * y 0 := by
      have he' : square y = square x + 1 - 2*x 0 := by
        simp [square, y, pole, Pi.single_apply, Fin.sum_univ_succ]
        ring
      rw [he', hs]
      simp [y, pole]
      ring
    rw [reflect, ← hd, div_self hp.ne', one_smul, show y = pole - x from rfl, sub_sub_cancel]
  choose u _ _ hu using fun i => Real.exists_seq_rat_strictMono_tendsto (y i)
  let z (j : ℕ) : Point 2 := fun i => u i j
  have ht : Tendsto z atTop (𝓝 y) := tendsto_pi_nhds.mpr hu
  have hc : ContinuousAt reflect y := by unfold reflect square; fun_prop (disch := exact hp.ne')
  refine ⟨reflect ∘ z, hy ▸ hc.tendsto.comp ht, fun j => ⟨?_, reflection_unit _⟩⟩
  exact Simple.image (x := z j) (fun i => SubfieldClass.ratCast_mem _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid
end
