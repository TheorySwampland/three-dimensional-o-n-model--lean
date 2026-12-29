module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Round.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Round.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite-order radial expansions also hold in the physical field
norm, with a constant independent of the cutoff radius and curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical MeasureTheory Set Metric Real
open QFTInfra.Foundation (Point radius)
open scoped ContDiff

variable {μ : FieldLaw 2} {c Δ s R : ℝ}

private theorem smooth_roundTerm (Δ : ℝ) (hR : 0 < R) (k : ℕ) :
    ContDiff ℝ ∞ (roundTerm Δ hR k) :=
  (contDiff_const.mul ((smooth_radius.div_const 4).pow k)).mul
    ((roundTest Δ (s := 0) le_rfl hR).smooth _)

private theorem compact_roundTerm (Δ : ℝ) (hR : 0 < R) (k : ℕ) :
    HasCompactSupport (roundTerm Δ hR k) :=
  (roundTest_window Δ (s := 0) le_rfl hR).1.mul_left

@[no_expose] def roundTermTest (Δ : ℝ) (hR : 0 < R) (k : ℕ) : RealTest :=
  (compact_roundTerm Δ hR k).toSchwartzMap (smooth_roundTerm Δ hR k)

theorem roundTermTest_apply (Δ : ℝ) (hR : 0 < R) (k : ℕ) (x : Point 2) :
    roundTermTest Δ hR k x = roundTerm Δ hR k x := by
  unfold roundTermTest
  rfl

abbrev roundSlopeTest (Δ : ℝ) (hR : 0 < R) : RealTest := roundTermTest Δ hR 1

theorem valued_round (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s R : ℝ} (hs : 0 ≤ s) (hR : 0 < R),
      ‖Probe.valued hu (roundTest Δ hs hR)‖ ≤ C*R^(3-Δ) := by
  obtain ⟨C,hC,h⟩ := valued_radius hu hΔ
  refine ⟨C,hC,fun {s R} hs hR => ?_⟩
  have hh := h hR (show (0:ℝ) ≤ 1 by norm_num) (roundTest Δ hs hR) fun x => ?_
  · simpa only [mul_one] using hh
  · rw [Real.norm_eq_abs,abs_of_nonneg ((roundTest_window Δ hs hR).2 x),one_mul]
    by_cases hx : radius x ≤ 2*R
    · rw [indicator_of_mem hx]
      exact (roundTest_le Δ hs hR x).trans (rpow_le_one_of_one_le_of_nonpos
        (le_add_of_nonneg_right (show 0 ≤ s*radius x^2/4 by positivity))
        (by linarith only [hΔ.2]))
    · rw [indicator_of_notMem hx,roundTest_zero Δ hs hR (le_of_not_ge hx)]

theorem valued_round_expansion (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) {s R : ℝ} (hs : 0 ≤ s) (hR : 0 < R),
      ‖Probe.valued hu (roundTest Δ hs hR -
        ∑ k ∈ Finset.range (n+1), s^k • roundTermTest Δ hR k)‖ ≤
          C*R^(3-Δ)*roundTaylorBound Δ s R n := by
  obtain ⟨C,hC,h⟩ := valued_ball hu hΔ
  refine ⟨C,hC,fun n {s R} hs hR => h hR (roundTaylorBound_nonneg Δ hs R n) _ fun x => ?_⟩
  simp only [sub_apply,sum_apply,smul_apply,smul_eq_mul,roundTermTest_apply,Real.norm_eq_abs]
  have he : (closedBall (0:Point 2) (2*R)).indicator (fun _ => roundTaylorBound Δ s R n) x =
      roundTaylorBound Δ s R n * (closedBall (0:Point 2) (2*R)).indicator (fun _ => 1) x := by
    by_cases hx : x ∈ closedBall (0:Point 2) (2*R) <;> simp [hx]
  rw [← he]
  exact roundTest_expansion Δ n hs hR x

theorem valued_round_taylor (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s R : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hR : 0 < R),
      ‖Probe.valued hu (roundTest Δ hs.1 hR -
        roundTest Δ (s := 0) le_rfl hR - s • roundSlopeTest Δ hR)‖ ≤ C*R^(3-Δ+4)*s^2 := by
  obtain ⟨C,hC,h⟩ := valued_ball hu hΔ
  refine ⟨C*|(Δ-3)*(Δ-4)|,mul_nonneg hC (abs_nonneg _),fun {s R} hs hR => ?_⟩
  let B := |(Δ-3)*(Δ-4)| * R^4 * s^2
  have hB : 0 ≤ B := by unfold B; positivity
  have he (x : Point 2) :
      (closedBall (0:Point 2) (2*R)).indicator (fun _ => B) x =
        B * (closedBall (0:Point 2) (2*R)).indicator (fun _ => 1) x := by
    by_cases hx : x ∈ closedBall (0:Point 2) (2*R) <;> simp [hx]
  refine (h hR hB _ (fun x => ?_)).trans_eq ?_
  · rw [← he]
    simpa only [sub_apply,smul_apply,smul_eq_mul,roundSlopeTest,roundTermTest_apply,
      Real.norm_eq_abs,B] using roundTest_taylor Δ (by linarith only [hΔ.2]) hs hR x
  · have hr : R^(4:ℝ) = R^4 := rpow_natCast _ 4
    rw [rpow_add hR,hr]
    dsimp only [B]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
