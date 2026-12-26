module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Record.Ordinary
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! A lower bound for the two windows passes to the same continuum law
for each fixed dyadic gap. The choice of record sequence can vary with
the gap, because the mixed moments converge over the whole mesh filter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion

open Critical Filter NonGaussian Threshold
open Harmonic.Magnetic (mesh vanishing)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}

theorem step_tendsto : Tendsto step atTop atBot :=
  Ratio.tendsto_atBot_of_vanishing (vanishing (tendsto_add_atTop_nat 2))

/-- The axial pair at separation 4R reads the complex covariance at
unit distance. Monotonicity and the axial upper bound compare it to A(R). -/
theorem step_density_lower (h : Regular ν z (3 / 4)) (hg : GridLimit ν z (powerKernel (3 / 4))) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ j : ℕ in atTop, L ≤ (z (step j)).val ^ 2 * A ν (2 ^ j) := by
  have hc := pointDecayConstant_pos
  refine ⟨(1 / 2) / pointDecayConstant, by positivity, ?_⟩
  have ht := (axial_limit hg).comp (tendsto_add_atTop_nat 2)
  filter_upwards [ht.eventually_const_lt (by norm_num : (1 : ℝ) / 2 < 1)] with j hj
  have ha := axial_antitone h.free (show (2 : ℕ) ^ j ≤ 2 ^ (j + 2) from
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hu := axial_upper h.free (by positivity : 0 < (2 : ℕ) ^ j)
  rw [mul_div_assoc] at hu
  rw [div_le_iff₀' hc, mul_left_comm]
  exact hj.le.trans (mul_le_mul_of_nonneg_left (ha.trans hu) (sq_nonneg _))

/-- The continuum lower bound is independent of the gap. First fix the
gap and send the two lattice radii to infinity along its records. -/
theorem uniform_lower (h : Input ν S z μ (3 / 4)) (hg : GridLimit ν z (powerKernel (3 / 4)))
    (ht : TwoScale ν) (hr : Records ν) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℕ, 2 ≤ d →
      ε ≤ (moment μ [near d, near d] [far d, far d]).re := by
  obtain ⟨C, hC, hrec⟩ := hr
  obtain ⟨c, hc, hlower⟩ := ht C hC
  obtain ⟨L, hL, hdensity⟩ := step_density_lower h.toRegular hg
  have hm := mass_pos
  refine ⟨c * L ^ 2 / mass ^ 4, by positivity, ?_⟩
  intro d hd
  have hs := (tendsto_moment h.limit [near d, near d] [far d, far d]).comp
    (step_tendsto.comp (tendsto_add_atTop_nat d))
  refine ge_of_tendsto_of_frequently ((Complex.continuous_re.tendsto _).comp hs) ?_
  refine ((hrec d hd).and_eventually
    (hlower.and ((tendsto_add_atTop_nat d).eventually hdensity))).mono ?_
  rintro i ⟨hgood, hi, ha⟩
  have hb := hi (i + d) (Nat.add_le_add_left hd i) hgood _ (weight_window (by positivity))
  change _ ≤ (moment (law ν S z (step (i + d))) [near d, near d] [far d, far d]).re
  rw [moment_mesh ν h.raw]
  calc
    _ ≤ c * ((z (step (i + d))).val ^ 2 * A ν (2 ^ (i + d))) ^ 2 / mass ^ 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le ha 2)
        hc.le) (by positivity)
    _ = ((z (step (i + d))).val / mass) ^ 4 * (c * A ν (2 ^ (i + d)) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion
