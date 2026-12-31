module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray.Restore
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Positivity

/-! Interpolate a finite list of values linearly in any target
module. This lets the nonlinear choice of a finite inverse be made
only on the sample points of each degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Finset Meet.Weight
open Word.Arm (Sampling)
open scoped Classical

variable {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {k : ℕ}

def basis (u : Sampling X k) (i : Fin u.n) (x : X) := u.restore (Pi.single i 1) (fun _ => x)

def assemble (u : Sampling X k) (v : Fin u.n → E) (x : X) : E :=
  ∑ i, basis u i x • v i

def Graded (k : ℕ) (f : X → E) : Prop :=
  ∀ (u : Sampling X k) (x : X), assemble u (f ∘ u.point) x = f x

theorem assemble_map (u : Sampling X k) (v : Fin u.n → E) (x : X) (L : E →ₗ[ℝ] F) :
    L (assemble u v x) = assemble u (L ∘ v) x := by
  simp only [assemble,map_sum,map_smul,Function.comp_apply]

theorem assemble_scalar (u : Sampling X k) (v : Fin u.n → ℝ) (x : X) :
    assemble u v x = u.restore v (fun _ => x) := by
  have hz : ∑ i, v i • (Pi.single i 1 : Fin u.n → ℝ) = v := by
    simp_rw [← Pi.single_smul,smul_eq_mul,mul_one]
    exact univ_sum_single v
  conv_rhs => rw [← hz,map_sum]
  simp only [assemble,basis,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem identity (u : Sampling X 1) (x : X) : assemble u u.point x = x := by
  obtain ⟨L,_,hL⟩ := exists_dual_vector'' ℝ (assemble u u.point x - x)
  have he : assemble u (L ∘ u.point) x = L x := by
    rw [assemble_scalar]
    exact u.diagonal ((continuousMultilinearCurryFin1 ℝ X ℝ).symm L) x
  have he' : L (assemble u u.point x) = L x := (assemble_map u u.point x L.toLinearMap).trans he
  rw [map_sub,he',sub_self] at hL
  exact sub_eq_zero.mp (norm_eq_zero.mp hL.symm)

theorem Graded.map {f : X → E} (h : Graded k f) (L : E →ₗ[ℝ] F) :
    Graded k (fun x => L (f x)) := by
  intro u x
  exact (assemble_map u (f ∘ u.point) x L).symm.trans (congrArg L (h u x))

theorem Graded.sum {I : Type} {S : Finset I} {f : I → X → E}
    (h : ∀ i ∈ S, Graded k (f i)) : Graded k (fun x => ∑ i ∈ S, f i x) := by
  intro u x
  simp only [assemble,Function.comp_apply,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => h i hi u x

theorem scalar_multiple (p : Coeff X ℝ k) (v : E) :
    Graded k (fun x => p (fun _ => x) • v) := by
  intro u x
  simp only [assemble,Function.comp_apply,smul_smul,← sum_smul]
  exact congrArg (· • v) ((assemble_scalar u (fun i => p (fun _ => u.point i)) x).trans (u.diagonal p x))

theorem assembled (u : Sampling X k) (v : Fin u.n → E) :
    Graded k (assemble u v) :=
  Graded.sum (S := univ) (f := fun i x => basis u i x • v i)
    (fun i _ => scalar_multiple (u.restore (Pi.single i 1)) (v i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
