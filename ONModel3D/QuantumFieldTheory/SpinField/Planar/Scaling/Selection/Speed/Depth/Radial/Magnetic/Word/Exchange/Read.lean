module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Independent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Self
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare two readings of the same marked source on their own ring. The error depends on the signed testing bound and the first absolute moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset Real TreeJet WordJet PowerSeries
open Wedge (Matches tolerance)
open scoped Classical Topology

variable {Ω I J O : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype O]
    {Q : Model Ω} {P : Kernel Ω I} {Y : Kernel Ω J} {T : Kernel Ω O}
    {k : ℕ} {r δ η M E B c : ℝ} {f : I → Direction} {u v : J → Direction}

def source (Q : Model Ω) (P : Kernel Ω I) (f : I → Direction) (Y : Kernel Ω J) :=
  fun a => Q.law (report P f * report Y a)

theorem project (h : Q.Accurate Y P (Expense.empty Ω) k r δ η)
    (hM : 0 ≤ M) (hf : ∀ i, testNorm k r (f i) ≤ M) :
    Matches Q Y k r (Q.predict Y P k r δ f) (source Q P f Y) (η*M) := by
  intro a ha
  rw [source,Expense.tested,Expense.scored]
  exact (Expense.test_difference ha zero_le_one (Expense.self_error h hf hM)).trans_eq (mul_one _)

omit [Fintype J] in
theorem difference (hu : ∀ i, testNorm k r (u i) ≤ M)
    (hv : ∀ i, testNorm k r (v i) ≤ 3*M) (i : J) :
    testNorm k r ((u-v) i) ≤ 4*M := by
  rw [Pi.sub_apply]
  exact (map_sub_le_add ..).trans ((add_le_add (hu i) (hv i)).trans_eq (by ring))

theorem distance {F : (J → Direction) → Direction}
    (h : Matches Q Y k r u F E) (g : Matches Q Y k r v F B)
    (hs : Q.Faithful Y k r (tolerance k) η) (hM : 0 ≤ M)
    (hu : ∀ i, testNorm k r (u i) ≤ M) (hv : ∀ i, testNorm k r (v i) ≤ 3*M) :
    Q.fare Y k r (u-v) ≤ 2*((k:ℝ)+1)*(B+E+η*(4*M)) := by
  refine Wedge.detect hs (by positivity) (difference hu hv) ?_
  intro a ha
  let b := fun i => C (a i)
  have hb (i) : testNorm k r (b i) ≤ 1 := by
    unfold b
    rw [testNorm,radius_C,realNorm_eq,ha]
  have hx := (map_sub_le_add ..).trans (add_le_add (g b hb) (h b hb))
  rw [sub_sub_sub_cancel_left] at hx
  rw [Wedge.difference_mean Q Y u v b]
  exact hx

theorem joint_change {a : O → Direction}
    (hs : Q.Faithful (Y.join T) k r δ η) (hd : 0 ≤ δ)
    (hM : 0 ≤ M) (h : ∀ i, testNorm k r ((u-v) i) ≤ M)
    (ha : ∀ i, testNorm k r (a i) ≤ 1) :
    testNorm k r (source Q Y u T a - source Q Y v T a) ≤
      (1+δ)*Q.fare Y k r (u-v)+η*M := by
  rw [source,source,report_mul,report_mul]
  have he (i : J × O) :
      testNorm k r (u i.1 * a i.2 - v i.1 * a i.2) ≤ testNorm k r ((u-v) i.1) := by
    rw [← sub_mul]
    exact (map_mul_le_mul ..).trans (mul_le_of_le_one_right (apply_nonneg ..) (ha _))
  refine (hs.change _ _ hM (fun i => (he i).trans (h _))).trans
    (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  refine (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (he i) (Q.charge_nonneg (Y.join T) i)).trans_eq ?_
  rw [Fintype.sum_prod_type,Model.fare]
  exact sum_congr rfl fun i _ => by dsimp only; rw [← sum_mul,Q.left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
