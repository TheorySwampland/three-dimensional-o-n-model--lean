module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Walk

/-! A common strictly positive field on every site approximates any finite list of boundary sources. Coefficient continuity holds without an upper bound on the support size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

open MvPolynomial (affineLineRestriction)
variable {J : Type*} [Fintype J] {N : ℕ+} {i : Fin N}
  {P : MvPolynomial (Axis J N) ℝ} {e w x : Axis J N → ℝ}

def adjust (w : Axis J N → ℝ) (s : ℝ) (v : Axis J N → ℝ) := v + s • w

theorem homogeneous (h : P.IsHomogeneous d) (l : List (Axis J N → ℝ)) :
    (applyList l P).IsHomogeneous (d-l.length) := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    rw [applyList,List.length_cons,Nat.sub_add_eq]
    exact dir_homogeneous a ih

theorem eval_perturb (h : P.IsHomogeneous d) (l : List (Axis J N → ℝ))
    (w : Axis J N → ℝ) : Continuous fun b : ℝ × (Axis J N → ℝ) =>
      MvPolynomial.eval b.2 (applyList (l.map (adjust w b.1)) P) := by
  induction l with
  | nil => exact P.continuous_eval.comp continuous_snd
  | cons u l ih =>
    simp only [List.map_cons,applyList]
    apply continuous_dir (d := d-l.length) (v := fun s => adjust w s u)
      (F := fun s => applyList (l.map (adjust w s)) P) _ ih
    · unfold adjust;fun_prop
    exact fun s => (show (applyList (l.map (adjust w s)) P).IsHomogeneous (d-l.length)
      from by simpa only [List.length_map] using homogeneous h (l.map (adjust w s)))

theorem continuous_perturb (h : P.IsHomogeneous d) (l : List (Axis J N → ℝ))
    (x e w : Axis J N → ℝ) (r : ℝ) : Continuous fun s =>
      Pole.along x (adjust w s e) r (applyList (l.map (adjust w s)) P) := by
  apply continuous_pi
  intro n
  simp only [Pole.along,coeff_C_mul]
  apply Continuous.const_mul
  apply continuous_coeff_of_natDegree_le (d := d)
  · exact fun s => ((homogeneous h (l.map (adjust w s))).natDegree_affineLineRestriction_le
      x (adjust w s e)).trans (Nat.sub_le ..)
  intro t
  simp only [line_eval]
  have hc : Continuous (fun s => (s,x+t • adjust w s e)) := by unfold adjust;fun_prop
  simpa only [Function.comp_def] using (eval_perturb h l w).comp hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end
