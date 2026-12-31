module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Duhamel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Matrix
import Mathlib.Tactic.Ring

/-! Expand both sides of an oblique projection on fixed finite supports. Only the scalar coefficients and the inverse of the pairing matrix need to vary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Perturb

open Cut
open Filter
open scoped RealInnerProductSpace Ring Topology

variable {κ ι τ : Type} [Fintype κ] [Fintype ι] [Fintype τ]
    {a : ι → Label} {b : τ → Label} {c d : κ → Combination}
    {u : κ → ι → ℝ} {v : κ → τ → ℝ}

def list (a : ι → Label) (u : κ → ι → ℝ) (i : κ) : Combination :=
  ∑ j, Finsupp.single (a j) (u i j)

abbrev Index (κ ι τ : Type) := κ × κ × τ × ι

def coefficient (u : κ → ι → ℝ) (v : κ → τ → ℝ) (D : (κ → ℝ) →L[ℝ] κ → ℝ)
    (j : Index κ ι τ) := entry j.1 j.2.1 D * v j.2.1 j.2.2.1 * u j.1 j.2.2.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : Label → E)

omit [Fintype κ] in
theorem list_apply (a : ι → Label) (u : κ → ι → ℝ) (i : κ) :
    evaluate x (list a u i) = ∑ j, u i j • x (a j) := by
  simp only [list,map_sum,evaluate_single]

theorem form (T : E →L[ℝ] E) (a : ι → Label) (b : τ → Label)
    (u : κ → ι → ℝ) (v : κ → τ → ℝ) (y : E) :
    let A := scene T (evaluate x) (list a u) (list b v)
    let D := (gram (evaluate x) (list a u) (list b v))⁻¹ʳ
    A.f (A.g y) = ∑ j : Index κ ι τ,
      (coefficient u v D j * ⟪x (b j.2.2.1),y⟫) • x (a j.2.2.2) := by
  intro A D
  have he (i : κ) : A.g y i = ∑ j, v i j * ⟪x (b j),y⟫ := by
    change ⟪evaluate x (list b v i),y⟫ = _
    rw [list_apply,sum_inner]
    exact Finset.sum_congr rfl fun _ _ => real_inner_smul_left _ _ _
  change synth (evaluate x ∘ list a u) (D (A.g y)) = _
  simp only [synth_apply,Function.comp_apply,list_apply,apply_eq_sum,he,
    Finset.mul_sum,Finset.sum_smul]
  simp only [Finset.smul_sum,smul_smul,
    Index,Fintype.sum_prod_type,coefficient]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  ring

theorem change (T : E →L[ℝ] E) (a : ι → Label) (b : τ → Label)
    (u u' : κ → ι → ℝ) (v v' : κ → τ → ℝ) :
    Change (scene T (evaluate x) (list a u) (list b v))
      (scene T (evaluate x) (list a u') (list b v')) x
      (fun j : Index κ ι τ => a j.2.2.2) (fun j => b j.2.2.1)
      (fun j => coefficient u v (gram (evaluate x) (list a u) (list b v))⁻¹ʳ j -
        coefficient u' v' (gram (evaluate x) (list a u') (list b v'))⁻¹ʳ j) := by
  refine ⟨rfl,fun y => ?_⟩
  rw [form,form,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [sub_mul,sub_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Perturb
end
