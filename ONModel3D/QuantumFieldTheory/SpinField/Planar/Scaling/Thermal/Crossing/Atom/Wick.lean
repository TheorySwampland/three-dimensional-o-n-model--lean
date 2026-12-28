module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Separated
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Wick
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Floor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import Mathlib.Tactic.FinCases

/-! Compare the nonvacuum real dipole to the equal-charge pair.
In the difference of the two channels only the colorings 0011 and
1100 have positive coefficients. Their Wick bounds are exactly the
vacuum pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Atom

open Critical Critical.Interaction NonGaussian NonGaussian.Pairing
open QFTInfra.Foundation Mobius Spectrum Filter MeasureTheory Finset
open Collision (powerKernel)
open Collision.Split (bump bump_at)

def difference (l : Fin 4 → Fin 2) : ℝ :=
  (polarization alternating l + polarization reversed l) / 2 - polarization pairedCharge l

def main (l : Fin 4 → Fin 2) : ℝ :=
  if l 0 = l 1 ∧ l 2 = l 3 ∧ l 0 ≠ l 2 then 1/2 else 0

set_option maxHeartbeats 1300000 in
theorem difference_le (l : Fin 4 → Fin 2) : difference l ≤ main l := by
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := Wick.labels.surjective l
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [difference, main, polarization, Wick.labels_apply, alternating, reversed,
      pairedCharge, Fin.prod_univ_four, Complex.mul_re, Complex.mul_im]

set_option maxHeartbeats 1300000 in
theorem main_wick (C : Fin 4 → Fin 4 → ℝ) :
    ∑ l, main l * wickSum (sameColor l C) = C 0 1 * C 2 3 := by
  rw [← Equiv.sum_comp Wick.labels]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [main, sameColor, wickSum, Wick.labels_apply]
  ring

theorem combine {P : Stress.Four} {Δ : ℝ} {μ : Spectrum} (h : Resolution P Δ μ)
    {ξ : ℂ} (hi : Interior ξ) :
    value μ ξ .singlet - value μ ξ .charged =
      (4 * ‖ξ‖) ^ (2 * Δ) * ∑ l, difference l * P l (point ∘ frame ξ) := by
  have he : value μ ξ .singlet - value μ ξ .charged =
      (pattern P Δ alternating ξ + pattern P Δ reversed ξ) / 2 - pattern P Δ pairedCharge ξ := by
    rw [h.alternate _ hi, h.reverse _ hi, h.equal _ hi]
    ring
  rw [he]
  simp only [pattern, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, Finset.sum_div]
  exact sum_congr rfl fun l _ => by unfold difference; ring

variable {σ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {Δ : ℝ} {μ : Spectrum}

theorem kernel_nonneg (hm : RepresentsMoments σ M) (hk : RepresentsSeparated M K)
    (hw : WordBound σ) (l : Fin 4 → Fin 2) (x : Config 2 4) (hx : Function.Injective x) :
    0 ≤ K 4 l x :=
  ge_of_tendsto (FirstZero.Ball.word_limit hm hk l hx (F := fun k i => bump (x i) k)
    Rotation.radius_tendsto (fun k i => bump_at (x i) k)) (Eventually.of_forall fun k =>
      (hw.comparison l (f := fun i => bump (x i) k) (fun i => (bump_at (x i) k).nonneg)).1)

theorem comparison (h : Resolution (K 4) Δ μ) (hm : RepresentsMoments σ M)
    (hk : RepresentsSeparated M K) (hw : WordBound σ) (hc : Conformal K Δ)
    (hu : K 2 ![0,0] ![0,Pi.single 0 1] = 1) {ξ : ℂ} (hi : Interior ξ) :
    value μ ξ .singlet - value μ ξ .charged ≤ 1 := by
  let x := point ∘ frame ξ
  let C (i j : Fin 4) := powerKernel Δ (x i) (x j)
  have hx : Function.Injective x := point_injective.comp hi.frame_injective
  have h₀ : 0 < 4 * ‖ξ‖ := mul_pos (by norm_num) (norm_pos_iff.mpr hi.1)
  have hv : (4 * ‖ξ‖) ^ (2 * Δ) * (C 0 1 * C 2 3) = 1 := by
    simp only [C, x, Function.comp_apply, Wick.power]
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← paired, paired_frame,
      ← Real.rpow_add h₀, show 2 * Δ + -2 * Δ = 0 by ring, Real.rpow_zero]
  rw [combine h hi, ← hv, ← main_wick]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ?_) (by positivity)
  refine (mul_le_mul_of_nonneg_right (difference_le l) (kernel_nonneg hm hk hw l x hx)).trans ?_
  apply mul_le_mul_of_nonneg_left (separated_wick hm hk hw hc hu l x hx)
  unfold main
  split <;> norm_num

theorem axis_le (h : Resolution (K 4) Δ μ) (hm : RepresentsMoments σ M)
    (hk : RepresentsSeparated M K) (hw : WordBound σ) (hc : Conformal K Δ)
    (hu : K 2 ![0,0] ![0,Pi.single 0 1] = 1) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (∫ x, r ^ x.1 ∂μ .singlet) ≤ value μ r .charged := by
  have hb := comparison h hm hk hw hc hu (interior_real hr hr')
  rw [value, ite_eq_left rfl] at hb
  simp only [partialWave_real hr] at hb
  linarith only [hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Atom
