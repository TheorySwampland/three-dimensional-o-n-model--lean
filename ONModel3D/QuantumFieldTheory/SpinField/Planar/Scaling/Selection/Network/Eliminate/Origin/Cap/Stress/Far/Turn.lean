module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Far.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Template.Price
import Mathlib.Tactic.Ring

/-! Internal reflections on finite magnetic tables. They preserve clean
supports and commute with placement and scaling. Sampling gives exactly
the two reflections dual to the spectator average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Far

open Critical QFTInfra.Foundation MvPolynomial
open Planar.Stress.Fixed.Construction.Displacement
open Report.Projection (turn turn_apply)
open Mobius Mobius.Table

variable {V : Set (Point 2)} {Z : Table}

def recolor (j : Fin 2) : Table →ₐ[ℝ] Table :=
  aeval fun v => C (if v.1 = j then (-1:ℝ) else 1) * X v

theorem recolor_leg (j : Fin 2) (v : Fin 2 × Point 2) :
    recolor j (X v) = C (if v.1 = j then (-1:ℝ) else 1) * X v := aeval_X _ _

theorem recolor_word (j : Fin 2) (w : Finset (Fin 2 × Point 2)) :
    recolor j (word w) = (∏ v ∈ w, if v.1 = j then (-1:ℝ) else 1) • word w := by
  rw [Table.word,map_prod,smul_eq_C_mul,map_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => recolor_leg j v

theorem recolor_clean (j : Fin 2) (hZ : Z ∈ Clean V) : recolor j Z ∈ Clean V := by
  refine clean_induction (p := fun T => recolor j T ∈ Clean V) hZ
    (fun w hw hi => ?_) (by rw [map_zero]; exact zero_mem _)
    (fun _ _ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂)
    (fun a _ h => by rw [map_smul]; exact Submodule.smul_mem _ a h)
  rw [recolor_word]
  exact Submodule.smul_mem _ _ (clean_word hw hi)

theorem push_recolor (j : Fin 2) (f : Point 2 → Point 2) (u : Point 2 → ℝ) (Z : Table) :
    push f u (recolor j Z) = recolor j (push f u Z) := by
  refine DFunLike.congr_fun (f := (push f u).comp (recolor j))
    (g := (recolor j).comp (push f u)) (algHom_ext fun v => ?_) Z
  rw [AlgHom.comp_apply,AlgHom.comp_apply,recolor_leg,push_X,map_mul,map_mul,
    algHom_C,algHom_C,push_X,recolor_leg]
  exact mul_left_comm _ _ _

theorem sample_recolor (j : Fin 2) (z : ℝ) (π : Point 2 → Site) (Z : Table) :
    sample z π (recolor j Z) = fun σ => sample z π Z (turn j σ) := by
  funext σ
  have h : (eval fun v : Fin 2 × Point 2 => z * (σ (π v.2)).val v.1).comp
      (recolor j).toRingHom =
      eval fun v : Fin 2 × Point 2 => z * (turn j σ (π v.2)).val v.1 := by
    refine ringHom_ext (fun a => ?_) fun v => ?_
    · have he : recolor j (C a) = (C a : Table) := by rw [algHom_C]; rfl
      exact (congrArg _ he).trans ((eval_C a).trans (eval_C a).symm)
    change eval _ (recolor j (X v)) = _
    rw [recolor_leg,map_mul,eval_C,eval_X,eval_X,turn_apply]
    split <;> ring
  exact RingHom.congr_fun h Z

def evenPart (j : Fin 2) (Z : Table) : Table := (1/2 : ℝ) • (Z + recolor j Z)

def balanced (Z : Table) : Table := evenPart 0 (evenPart 1 Z)

theorem even_clean (j : Fin 2) (hZ : Z ∈ Clean V) : evenPart j Z ∈ Clean V :=
  Submodule.smul_mem _ _ (add_mem hZ (recolor_clean j hZ))

theorem balanced_clean (hZ : Z ∈ Clean V) : balanced Z ∈ Clean V :=
  even_clean 0 (even_clean 1 hZ)

private theorem sample_even (j : Fin 2) (z : ℝ) (π : Point 2 → Site) (x : Point 2) (Δ e : ℝ) (Z : Table) :
    sample z π (place x (scaled Δ e (evenPart j Z))) =
      Fold.average j (sample z π (place x (scaled Δ e Z))) := by
  have he : place x (scaled Δ e (evenPart j Z)) = evenPart j (place x (scaled Δ e Z)) := by
    simp only [evenPart,place,scaled,stretch,map_smul,map_add,push_recolor,
      smul_add,smul_comm (e^(3:ℝ))⁻¹ (1/2:ℝ)]
  rw [he,evenPart,sample_smul,sample_add,sample_recolor]
  rfl

theorem sample_balanced (z : ℝ) (π : Point 2 → Site) (x : Point 2) (Δ e : ℝ) (Z : Table) :
    sample z π (place x (scaled Δ e (balanced Z))) =
      Fold.average 0 (Fold.average 1 (sample z π (place x (scaled Δ e Z)))) := by
  rw [balanced,sample_even,sample_even]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Far
end
