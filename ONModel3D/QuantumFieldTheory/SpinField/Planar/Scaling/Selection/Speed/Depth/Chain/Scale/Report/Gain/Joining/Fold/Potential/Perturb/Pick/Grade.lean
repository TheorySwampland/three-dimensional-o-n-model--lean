module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Sample

/-! Recover the ordered homogeneous expansion of a graded jet directly from its actual interpolation samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick

open Finset
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Form extract weight weight_power)
open Word.Arm (Sampling)
open scoped Classical

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {D d i n N J k : ℕ}

open Meet.Weight (Coeff)

theorem form {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X → E} (u : Sampling X n) (h : Jet.Graded n P) : Form n P := by
  intro I _ v
  let L (i : Fin u.n) : Coeff X ℝ n := u.restore (Pi.single i 1)
  let W (w : Fin n → I) := ∑ i, L i (fun j => v (w j)) • P (u.point i)
  refine ⟨W,fun a => ?_⟩
  rw [← h u]
  change (∑ i, L i (fun _ => ∑ j, a j • v j) • P (u.point i)) = _
  simp only [W,ContinuousMultilinearMap.map_sum,sum_smul,smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun i _ => ?_
  rw [(L i).map_smul_univ (fun j => a (w j)) (fun j => v (w j)),smul_eq_mul,smul_smul]

theorem extract_sub (D k : ℕ) (u v : ℝ → E) :
    extract D k (fun t => u t - v t) = extract D k u - extract D k v := by
  simp only [extract,smul_sub,sum_sub_distrib]

theorem extract_add (D k : ℕ) (u v : ℝ → E) :
    extract D k (fun t => u t + v t) = extract D k u + extract D k v := by
  simp only [extract,smul_add,sum_add_distrib]

theorem extract_total {I : Type} (S : Finset I) (D k : ℕ) (u : I → ℝ → E) :
    extract D k (fun t => ∑ i ∈ S, u i t) = ∑ i ∈ S, extract D k (u i) := by
  simp only [extract,smul_sum]
  rw [sum_comm]

theorem monomial (h : d ≤ D) (k : ℕ) (y : ℝ) (x : E) :
    extract D k (fun c => (c*y)^d • x) = if d = k then y^d • x else 0 := by
  simp only [extract,mul_pow,smul_smul,← mul_assoc]
  rw [← sum_smul,← sum_mul,weight_power h]
  split <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick
end
