module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Scale

/-! The same true coefficient series supplies both the observed discrepancy and the moments needed to remove a small denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k : ℕ} {x : X}
    {p q : Letters A} {M ε : ℝ}
open Magnetic.Word.Toll (evaluate)
open Meet.Reading (project)
variable {α : ℝ} {d : ℕ} {f g : X → Direction}

def scalar (F : Kernel (↥S → A) I) (U : ℤ → Reference.Expansion ℕ A X)
    (s : ℕ) (i : ℤ) (x : X) (k : ℕ) (a : I) :=
  WordJet.read k (density F U s i x a)

omit [MeasurableSpace A] in
theorem graded (F : Kernel (↥S → A) I) (U : ℤ → Reference.Expansion ℕ A X)
    (s : ℕ) (i : ℤ) (a : I) : Arm.Graded (fun x => density F U s i x a) :=
  Profile.unit_graded (Profile.test_graded U s i _)

theorem tested_scalar (hu : Reads (entries q S) U s i) (hp : ∀ y, 0 < entries q S y) :
    tested U s i p x k F =
      Switch.error (outcome p F) (outcome q F) (scalar F U s i x k) := by
  rw [tested_eq,Switch.error]
  refine sum_congr rfl fun a _ => ?_
  simp only [scalar,WordJet.read,mul_sum,Toll.weighted hu hp]

theorem moment (hu : Reads (entries q S) U s i) (ha : 0 < α) (hα : α ≤ 1)
    (h : Survey.sparseCost F.mass U s i x k d ≤ M) :
    Switch.size (outcome q F) (scalar F U s i (α • x) k) d ≤ M := by
  refine le_trans ?_ (Latent.size hu h)
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (read_scaled (graded F U s i a) ha hα x k) d)
    (outcome_nonneg ..)

theorem rare (hu : Reads (entries q S) U s i) (ha : 0 < α) (hα : α ≤ 1/4)
    (h : Survey.sparseCost F.mass U s i x k (d*2) ≤ M) :
    ∑ a, outcome q F a * Switch.loss d (scalar F U s i (α • x) k a)^2 ≤ α^d*M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Latent.size hu h) (pow_nonneg ha.le d))
  rw [Shield.size,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (outcome_nonneg ..)
  have h₁ := read_near (graded F U s i a) ha (by linarith)
    (Profile.unit_zero (Profile.test_graded U s i _) x) k
  rw [Switch.loss,← pow_mul,Nat.mul_comm d 2,pow_mul,pow_mul,← mul_pow]
  refine pow_le_pow_left₀ (sq_nonneg _) ?_ d
  rw [abs_mul,abs_of_pos zero_lt_two,mul_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h₁ _) (sq_nonneg _)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation
end
