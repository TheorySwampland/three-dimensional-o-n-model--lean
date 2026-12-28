module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion.Packet
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion.Packet

/-!
# The initial prediction bound for the fixed template

Each of the two spins in a pair contributes one critical arm. The magnetic
unit at the defining mesh cancels this cost before taking the sum of the
absolute weights. The remaining factor is the exact cubic normalization.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology


open Critical.Interaction hiding radius
open Construction QFTInfra.Field.CorrelationFunction
open Scaling.Thermal.Dose (arm)
open Construction.WallGate (Cost)
open Insertion.Radial (Index color)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

def stencilSize (Δ B : ℝ) (A : Tensor) : ℝ :=
  ∑ i, |Insertion.Radial.coefficient Δ B (Real.sqrt 2) A i|

theorem stencil_nonneg (Δ B : ℝ) (A : Tensor) : 0 ≤ stencilSize Δ B A :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem template_wall (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) (A : Tensor)
    {n : ℕ} (hn : 2 * R.val ≤ n) :
    (R.val : ℝ)^3 * prediction (template Δ B z R A) n ≤
      stencilSize Δ B A * ((z (inverseWidth R)).val * arm betaChi (box (R.val - 1)) 0)^2 := by
  let Z := (z (inverseWidth R)).val
  let w := Insertion.Radial.coefficient Δ B (Real.sqrt 2) A
  let X (i : Index) : Observable :=
    fun σ => (σ (endpoint R i)).val (color i) * (σ (-endpoint R i)).val (color i)
  let F (i : Index) := (w i * Z^2) • X i
  have he : (-(R.val : ℝ)^3) • template Δ B z R A = ∑ i, F i := by
    funext σ
    simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, F, X, w, Z, mul_assoc] using
      packet_single Δ B z R A σ
  have hb (i : Index) : IsBoundedObservable (F i) :=
    ((coordinate_bounded (endpoint R i) (color i)).mul
      (coordinate_bounded (-endpoint R i) (color i))).smul _
  have ha : (R.val : ℝ)^3 * prediction (template Δ B z R A) n = prediction (∑ i, F i) n := by
    rw [← he, prediction_smul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (R.val : ℝ)^3)]
  rw [ha, stencilSize, Finset.sum_mul]
  refine (prediction_finsetSum_le n F hb _).trans (Finset.sum_le_sum fun i _ => ?_)
  change prediction ((w i * Z^2) • X i) n ≤ |w i| * (Z * _)^2
  rw [prediction_smul, abs_mul, abs_of_nonneg (sq_nonneg Z), mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Arm.offset_prediction R.pos hn i.1 i.2.1 (color i)) (by positivity)

theorem template_wall_of_cost (hν : IsFreeBoundaryState betaChi ν)
    (hS : Scaling.IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {C : ℝ} (hC : 0 < C)
    (hc : ∀ᶠ k : ℕ in atTop, Cost betaChi (box (4 * k)) (box k) (cubeWall (4 * k)) C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ R : ℕ+ in atTop, ∀ n : ℕ, 2 * R.val ≤ n → ∀ (δ b : ℝ) (A : Tensor),
      (R.val : ℝ)^3 * prediction (template δ b z R A) n ≤ stencilSize δ b A * D^2 := by
  obtain ⟨D, hD, hd⟩ := unit_arm hν hS h hC hc
  refine ⟨D, hD, ?_⟩
  filter_upwards [hd] with R hR n hn δ b A
  have h0 : (0 : Site) ∈ box (R.val - 1) :=
    mem_box_norm.mpr (by rw [norm_zero]; exact Nat.cast_nonneg _)
  have ha := Scaling.Thermal.Dose.arm_nonneg NonGaussian.Threshold.betaChi_pos.le h0
  exact (template_wall δ b z R A hn).trans <| mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (z (inverseWidth R)).property.le ha) hR 2)
    (stencil_nonneg δ b A)

theorem initial_of_cost (hν : IsFreeBoundaryState betaChi ν)
    (hS : Scaling.IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {C : ℝ} (hC : 0 < C)
    (hc : ∀ᶠ k : ℕ in atTop, Cost betaChi (box (4 * k)) (box k) (cubeWall (4 * k)) C)
    (c : Part) : Initial Δ B z c := by
  obtain ⟨D, _, hd⟩ := template_wall_of_cost hν hS h hC hc
  have hs := stencil_nonneg Δ B (polarization c)
  refine ⟨16 ^ 3 * (stencilSize Δ B (polarization c) * D^2), by positivity, ?_⟩
  filter_upwards [hd] with R hR
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hR _ (by omega) Δ B (polarization c)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
