module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Mixed
import Mathlib.Tactic.Ring

/-! The limiting root of a table is unchanged if its velocities, its
coefficients and its law are transformed by the same matrix of labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn

open Critical Filter MeasureTheory
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Posterior
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law Stress.Shear.Net.Law.Limit
open MvPolynomial (eval C X)

variable {I : Type} {q : ProbabilityMeasure (Data I)} {c B : ℝ} (R : Axis → Axis → ℝ)

/-- A linear change of all velocity coordinates of a table. -/
def lift (x : Data I) : Data I
  | .inl (i,none,j) => x (.inl (i,none,j))
  | .inl (i,some d,j) => ∑ b, R d b * x (.inl (i,some b,j))
  | .inr j => x (.inr j)

theorem lift_continuous : Continuous (lift (I := I) R) := by
  refine continuous_pi fun k => ?_
  rcases k with ⟨i,_ | d,j⟩ | j
  · exact continuous_apply _
  · exact continuous_finsetSum _ fun b _ => continuous_const.mul (continuous_apply _)
  · exact continuous_apply _

/-- The law of the transformed table. -/
def lifted (q : ProbabilityMeasure (Data I)) : ProbabilityMeasure (Data I) :=
  q.map (lift R)

theorem lift_match [Countable I] :
    Match q (lifted R q) (lift R) signal (combined R) signal velocity :=
  ⟨⟨(lift_continuous R).measurable,rfl⟩,fun _ => measurable_pi_apply _,
    fun _ _ _ => measurable_pi_apply _,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

variable [Fintype I]

theorem read_lift (hc : 0 < c) (hB : 1 ≤ B) (hq : ∀ k, Controlled q c B (fun x => x k))
    (n : ℕ) (i : Fin n → I) (d : Fin n → Axis) (x : Data I) :
    Limit.read (lifted R q) id n i d (lift R x) =
      ∑ b : Fin n → Axis, (∏ k, R (d k) (b k)) * Limit.read q id n i b x :=
  ((lift_match R).mean_eq n i d x).trans (mean_combined hc hB hq R n i d _)

private theorem layer_lift (hc : 0 < c) (hB : 1 ≤ B)
    (hq : ∀ k, Controlled q c B (fun x => x k)) {T T' : Grid.Table I} (M : ℝ) {w w' : Weight I}
    (hi : ∀ n i, Grid.Included T' M n i ↔ Grid.Included T M n i)
    (hw : ∀ n i b, w n i b = ∑ d : Fin n → Axis, (∏ k, R (d k) (b k)) * w' n i d)
    (n : ℕ) (x : Data I) :
    layer (lifted R q) T' M w' n (lift R x) = layer q T M w n x := by
  unfold layer
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  by_cases h : Grid.Included T M n i
  · rw [ite_eq_left h,ite_eq_left ((hi n i).mpr h)]
    simp only [read_lift R hc hB hq,hw,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
  · rw [ite_eq_right h,ite_eq_right (mt (hi n i).mp h)]

theorem root_lift (hc : 0 < c) (hB : 1 ≤ B) (hq : ∀ k, Controlled q c B (fun x => x k))
    {T T' : Grid.Table I} (M : ℝ) {w w' : Weight I}
    (hi : ∀ n i, Grid.Included T' M n i ↔ Grid.Included T M n i)
    (hw : ∀ n i b, w n i b = ∑ d : Fin n → Axis, (∏ k, R (d k) (b k)) * w' n i d) (x : Data I) :
    root (lifted R q) T' M w' (lift R x) = root q T M w x :=
  congrArg₂ (· + ·) (layer_lift R hc hB hq M hi hw 2 x) (layer_lift R hc hB hq M hi hw 3 x)

/-- The substitution of the transformed coordinates in a polynomial. -/
def liftForm : Key I → MvPolynomial (Key I) ℝ
  | .inl (i,none,j) => X (.inl (i,none,j))
  | .inl (i,some d,j) => ∑ b, C (R d b) * X (.inl (i,some b,j))
  | .inr j => X (.inr j)

omit [Fintype I] in
theorem eval_lift (p : MvPolynomial (Key I) ℝ) (x : Data I) :
    eval x (MvPolynomial.aeval (liftForm R) p) = eval (lift R x) p := by
  have h : (eval x).comp (MvPolynomial.aeval (liftForm R)).toRingHom = eval (lift R x) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun k => ?_
    rcases k with ⟨i,_ | d,j⟩ | j <;> simp [liftForm,lift]
  exact congrArg (fun f : MvPolynomial (Key I) ℝ →+* ℝ => f p) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn
end
