module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Curve

/-! Products of homogeneous scalar coordinates pay the sum of the
degrees. A homogeneous operation on a weighted path therefore has
a graded coefficient in every degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Finset Meet.Weight
open Update.Power (Form extract extract_sum)
open scoped Classical

variable {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {I : Type} {k m d : ℕ}

theorem product (S : Finset I) (r : I → ℕ) (p : ∀ i, Coeff X ℝ (r i)) :
    ∃ q : Coeff X ℝ (∑ i ∈ S, r i), ∀ x, q (fun _ => x) = ∏ i ∈ S, p i (fun _ => x) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨ContinuousMultilinearMap.constOfIsEmpty ℝ _ 1,fun _ => by simp⟩
  | @insert i S hi ih =>
    obtain ⟨q,hq⟩ := ih
    rw [sum_insert hi]
    refine ⟨Meet.Coefficient.tensor rfl q (p i),fun x => ?_⟩
    rw [Meet.Coefficient.tensor_apply,hq,prod_insert hi,smul_eq_mul]

variable [Fintype I]

theorem weighted {P : E → F} (h : Form d P) (v : I → E) (r : I → ℕ)
    (p : ∀ i, Coeff X ℝ (r i)) (hr : ∀ w : Fin d → I, ∑ j, r (w j) ≤ m) (k : ℕ) :
    Graded k (fun x => extract m k (fun t =>
      P (∑ i, (t^r i * p i (fun _ => x)) • v i))) := by
  obtain ⟨L,hL⟩ := h v
  let c (x : X) (w : Fin d → I) := ∏ j, p (w j) (fun _ => x)
  have he (x : X) (t : ℝ) :
      P (∑ i, (t^r i * p i (fun _ => x)) • v i) =
        ∑ w, t^(∑ j, r (w j)) • (c x w • L w) := by
    rw [hL]
    simp only [prod_mul_distrib,prod_pow_eq_pow_sum,c,smul_smul]
  simp_rw [he,extract_sum hr]
  refine Graded.sum (f := fun w x => c x w • L w) fun w hw => ?_
  rw [← (mem_filter.mp hw).2]
  obtain ⟨q,hq⟩ := product univ (fun j => r (w j)) (fun j => p (w j))
  have hc (x) : c x w = q (fun _ => x) := (hq x).symm
  simp_rw [hc]
  exact scalar_multiple q (L w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
