module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Wedge
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! Weighted positive-charge insertion in a real axial field. The transverse
part of the two-point insertion is the weighted susceptibility. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe

open LeeYang
open ExternalField.Decay (continuous_coord)
open LayerBridge.Capacity (mean_add mean_sub mean_neg)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (tags)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D)

def load (b : V → ℝ) : Axis V N → ℝ :=
  beam b A.j + (-1 : ℝ) • beam b A.i

omit [Fintype V] in
theorem load_causal {b : V → ℝ} (hb : ∀ y, 0 ≤ b y) : load A b ∈ causal V A.j :=
  causal_beam hb A.ij.symm (by simp)

theorem signal_load (b : V → ℝ) (σ : V → Spin N) :
    signal A.j (load A b) σ =
      -((projection b A.i σ : ℂ) + Complex.I * projection b A.j σ) := by
  rw [load, signal_signed A.ij.symm]
  push_cast
  ring

theorem load_value (f b : V → ℝ) :
    moment (A.action f) A.j [load A b] = -mean (A.action f) (projection b A.i) := by
  simp [moment, tags, signal_load, mean_neg]

def axial (f b : V → ℝ) (x : V) :=
  mean (A.action f) (fun σ => (σ x).val A.i * projection b A.i σ)

theorem transverse (b : V → ℝ) (x : V) (t : ℝ) :
    mean (A.action (t • b)) (fun σ => (σ x).val A.j * projection b A.j σ) = row A b x t := by
  have h := Stiffness.Slab.covariance_sum (continuous_action A (t • b))
    (continuous_coord x A.j) b A.j
  have hc : ∀ y, covariance (A.action (t • b)) (fun σ => (σ x).val A.j)
      (fun σ => (σ y).val A.j) = A.T (t • b) x y := fun y =>
    ExternalField.Decay.covariance_axis (free A _) (fun _ => rfl) x y
  have hz : mean (A.action (t • b)) (fun σ => (σ x).val A.j) = 0 :=
    ExternalField.Decay.mean_axis (free A _) (fun _ => rfl) x
  simp only [hc] at h
  rw [covariance, hz, zero_mul, sub_zero] at h
  exact h

theorem load_leg_value (b : V → ℝ) (x : V) (t : ℝ) :
    moment (A.action (t • b)) A.j [load A b, leg A.i A.j x] =
      axial A (t • b) b x - row A b x t := by
  rw [← transverse, axial, ← mean_sub _ (F := fun σ => (σ x).val A.i * projection b A.i σ)
    (G := fun σ => (σ x).val A.j * projection b A.j σ)
    ((continuous_coord x A.i).mul (continuous_projection b A.i))
    ((continuous_coord x A.j).mul (continuous_projection b A.j)) (continuous_action A _), moment]
  refine congrArg _ (funext fun σ => ?_)
  simp [tags, signal_load, signal_leg A.ij, Complex.mul_re, mul_comm]

theorem load_mate_value (b : V → ℝ) (x : V) (t : ℝ) :
    moment (A.action (t • b)) A.j [load A b, mate A.i A.j x] =
      -(axial A (t • b) b x + row A b x t) := by
  rw [← transverse, axial, ← mean_add _ (F := fun σ => (σ x).val A.i * projection b A.i σ)
    (G := fun σ => (σ x).val A.j * projection b A.j σ)
    ((continuous_coord x A.i).mul (continuous_projection b A.i))
    ((continuous_coord x A.j).mul (continuous_projection b A.j)) (continuous_action A _),
    ← mean_neg, moment]
  refine congrArg _ (funext fun σ => ?_)
  simp [tags, signal_load, signal_mate A.ij, Complex.mul_re]
  ring

theorem load_pair_value (b : V → ℝ) (x y : V) {t : ℝ} (ht : 0 < t) :
    moment (A.action (t • b)) A.j [load A b, leg A.i A.j x, mate A.i A.j y] =
      mean (A.action (t • b)) (fun σ => dot A x y σ * projection b A.i σ) := by
  rw [← add_zero (mean _ _), ← wedge_projection A b x y ht,
    ← mean_add _ (F := fun σ => dot A x y σ * projection b A.i σ)
      (G := fun σ => wedge A x y σ * projection b A.j σ)
      ((continuous_dot A x y).mul (continuous_projection b A.i))
      ((continuous_wedge A x y).mul (continuous_projection b A.j)) (continuous_action A _), moment]
  refine congrArg _ (funext fun σ => ?_)
  simp [tags, signal_load, signal_leg A.ij, signal_mate A.ij, Complex.mul_re, Complex.mul_im,
    dot, wedge]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe
end
