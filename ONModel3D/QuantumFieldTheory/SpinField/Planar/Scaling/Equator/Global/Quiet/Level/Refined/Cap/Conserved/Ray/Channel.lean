module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Highest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Grade.Silent
import Mathlib.Tactic.FinCases

/-! A radial vector in a specified colour channel is orthogonal to the other one-point state. This condition is preserved by every spatial rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress.Geometry
open Stress.Insertion.Radial
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → ℂ} {x a b : E} {k : ℕ} {c : ℂ}
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ} {m i : Fin 2} {n : ℕ}
    {p : Point 2} {z : Config 2 n}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

open Frequency (TopPair)

def channel (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (m : Fin 2) : Submodule ℝ (Space G Δ) where
  carrier := {u | ∀ (l : Fin 1 → Fin 2), l 0 ≠ m → ∀ x : Config 2 1, Good x →
    ⟪u,state G Δ l x⟫ = 0}
  zero_mem' := fun _ _ _ _ => inner_zero_left _
  add_mem' := fun hu hv l hl x hx => by rw [inner_add_left,hu l hl x hx,hv l hl x hx,add_zero]
  smul_mem' := fun _ _ hu l hl x hx => by rw [real_inner_smul_left,hu l hl x hx,mul_zero]

include hc in
theorem channel_spatial (B : Stress.Tensor) (hB : B.transpose * B = 1)
    (u : Space G Δ) (hu : u ∈ channel G Δ m) : spatial G Δ B u ∈ channel G Δ m := by
  intro l hl y hy
  have ht : B.transpose.transpose * B.transpose = 1 := by
    rw [Matrix.transpose_transpose,mul_eq_one_comm.mp hB]
  have he : B.mulVec ∘ B.transpose.mulVec ∘ y = y := by
    funext i
    rw [Function.comp_apply,Function.comp_apply,Matrix.mulVec_mulVec,
      mul_eq_one_comm.mp hB,Matrix.one_mulVec]
  have hh := spatial_inner hc hB u (state G Δ l (B.transpose.mulVec ∘ y))
  rw [spatial_state hc hB _ (hy.spatial ht),he,hu l hl _ (hy.spatial ht)] at hh
  exact hh

def coefficient (m : Fin 2) (k : ℕ) (u v : Space G Δ) : ℂ :=
  jet (axis 0) (-axis 1) k (test hc u v m) 0

theorem silent {u v : Grade.level G Δ (Δ+k)} (h : TopPair (Grade.action hc hb (Δ+k)) k u v)
    (hu : u.val ∈ channel G Δ m) (hv : v.val ∈ channel G Δ m)
    (hz : coefficient hc m k u.val v.val = 0) :
    u ∈ Grade.silent G Δ (Δ+k) ∧ v ∈ Grade.silent G Δ (Δ+k) := by
  have ht (l : Fin 1 → Fin 2) (x : Config 2 1) (hx : Good x) :
      read u.val v.val (state G Δ l x) = 0 := by
    by_cases h₀ : l 0 = m
    · have h₁ : ![m] = l := by funext j; fin_cases j; exact h₀.symm
      have h₂ : ![x 0] = x := by funext j; fin_cases j; rfl
      have hm := (weight hc hb h m).highest hz (hx.2.2 0)
      rw [test,single_state hc m (hx.2.1 0) (hx.2.2 0),h₁,h₂] at hm
      exact hm
    simp only [read,hu _ h₀ _ hx,hv _ h₀ _ hx,Complex.ofReal_zero,mul_zero,add_zero]
  constructor
  · exact Grade.mem_silent.mpr fun l x hx => by rw [← read_re _ v.val,ht _ _ hx,Complex.zero_re]
  exact Grade.mem_silent.mpr fun l x hx => by rw [← read_im u.val,ht _ _ hx,Complex.zero_im]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
