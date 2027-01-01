module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Scale

/-! Evaluate the separation determinant with the same truncation on all four entries. The two triangular remainders cost only a second moment in the original law. -/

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

variable {Ω : Type} [Fintype Ω] {w : Ω → ℝ}
    {u v a b : Ω → X → Direction}

theorem triangle (hw : ∀ y, 0 ≤ w y) (ha : 0 < α) (hα : α ≤ 1) (hM : 0 ≤ M)
    (hu : ∀ y, Arm.Graded (u y)) (hv : ∀ y, Arm.Graded (v y))
    (hu' : Shield.size univ w k 2 (fun y => u y x) ≤ M)
    (hv' : Shield.size univ w k 2 (fun y => v y x) ≤ M) :
    ∑ y, w y * |WordJet.read k (u y (α • x)) * WordJet.read k (v y (α • x)) -
      WordJet.read k (u y (α • x) * v y (α • x))| ≤ α^(k+1)*M := by
  have h := Shield.mixed_size (m := 1) (s := univ) (fun y _ => hw y) hM hu' hv'
  simp only [pow_one] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (pow_nonneg ha.le _))
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_left_comm (α^(k+1))]
  exact mul_le_mul_of_nonneg_left (scaled_product (hu y) (hv y) ha hα x k) (hw y)

theorem summed (hw : ∀ y, 0 ≤ w y) {g : Ω → Direction}
    (he : ∀ d ≤ k, ∑ y, w y * |coeff d (g y)| ≤ ε) :
    ∑ y, w y * |WordJet.read k (g y)| ≤ (k+1:ℝ)*ε := by
  refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (abs_sum_le_sum_abs (fun d => coeff d (g y)) (range (k+1))) (hw y)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  simpa only [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ] using
    sum_le_sum (s := range (k+1)) fun d hd => he d (mem_range_succ_iff.mp hd)

set_option maxHeartbeats 600000 in
theorem determinant (hw : ∀ y, 0 ≤ w y) (ha : 0 < α) (hα : α ≤ 1) (hM : 0 ≤ M)
    (hu : ∀ y, Arm.Graded (u y)) (hv : ∀ y, Arm.Graded (v y))
    (ha₀ : ∀ y, Arm.Graded (a y)) (hb₀ : ∀ y, Arm.Graded (b y))
    (hu' : Shield.size univ w k 2 (fun y => u y x) ≤ M)
    (hv' : Shield.size univ w k 2 (fun y => v y x) ≤ M)
    (ha' : Shield.size univ w k 2 (fun y => a y x) ≤ M)
    (hb' : Shield.size univ w k 2 (fun y => b y x) ≤ M)
    (he : ∀ d ≤ k, ∑ y, w y * |coeff d
      (u y (α • x)*v y (α • x) - a y (α • x)*b y (α • x))| ≤ ε) :
    ∑ y, w y * |WordJet.read k (u y (α • x)) * WordJet.read k (v y (α • x)) -
      WordJet.read k (a y (α • x)) * WordJet.read k (b y (α • x))| ≤
        α^(k+1)*M + (k+1:ℝ)*ε + α^(k+1)*M := by
  have hd := summed (g := fun y => u y (α • x)*v y (α • x) -
    a y (α • x)*b y (α • x)) hw he
  refine le_trans ?_ (add_le_add
    (add_le_add (triangle hw ha hα hM hu hv hu' hv') hd)
    (triangle hw ha hα hM ha₀ hb₀ ha' hb'))
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_add,← mul_add,WordJet.read_sub,abs_sub_comm
    (WordJet.read k (a y (α • x)) * WordJet.read k (b y (α • x)))
    (WordJet.read k (a y (α • x)*b y (α • x)))]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub_le _ _ _).trans (add_le_add (abs_sub_le ..) le_rfl)) (hw y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation
end
