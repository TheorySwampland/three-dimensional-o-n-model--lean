module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive source on the unit sphere specifies both the local
intensity and its logarithmic length. Smooth bounded directions
include the cap, the plateau and the logarithmic exchange tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

open scoped ContDiff

abbrev LengthPair := (Point 2 → ℝ) → Point 2 → Point 2 → ℝ

def base (x : Point 2) := log (1 + quadratic x)

def roundLog (d : ℝ) (f : Point 2 → ℝ) (x : Point 2) := base x - log (f x) / d

def unitField (P : LengthPair) (d : ℝ) : PairField := fun z f => P (roundLog d f) 0 z

def SmoothTest (v : Point 2 → ℝ) : Prop :=
  ContDiff ℝ ∞ v ∧ ∃ B : ℝ, ∀ q, |v q| ≤ B

def Round (L : Point 2 → ℝ) : Prop := SmoothTest (L - base)

/-- Transport the logarithmic length with the local multiplier.
A vanishing multiplier denotes a point outside the chart. -/
def Carries (P : LengthPair) (g : Point 2 → Point 2) (k : Point 2 → ℝ) : Prop :=
  ∀ L M : Point 2 → ℝ, Round L → (∀ x, 0 < k x → M (g x) = L x + log (k x)) →
    ∀ x y, x ≠ y → 0 < k x → 0 < k y →
      P M (g x) (g y) = (k x)⁻¹ ^ 3 * (k y)⁻¹ ^ 3 * P L x y

variable {v w : Point 2 → ℝ} {ρ d T : ℝ}

theorem SmoothTest.compact (h : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    SmoothTest v := by
  obtain ⟨B, hB⟩ := h.continuous.bounded_above_of_compact_support hc
  exact ⟨h, B, fun q => by rw [← Real.norm_eq_abs]; exact hB q⟩

theorem SmoothTest.const (c : ℝ) : SmoothTest (fun _ => c) :=
  ⟨contDiff_const, |c|, fun _ => le_rfl⟩

theorem SmoothTest.add (hv : SmoothTest v) (hw : SmoothTest w) : SmoothTest (v + w) := by
  obtain ⟨A, ha⟩ := hv.2
  obtain ⟨B, hb⟩ := hw.2
  exact ⟨hv.1.add hw.1, A + B, fun q => (abs_add_le _ _).trans (add_le_add (ha q) (hb q))⟩

theorem SmoothTest.sub (hv : SmoothTest v) (hw : SmoothTest w) : SmoothTest (v - w) := by
  obtain ⟨A, ha⟩ := hv.2
  obtain ⟨B, hb⟩ := hw.2
  exact ⟨hv.1.sub hw.1, A + B, fun q => (abs_sub _ _).trans (add_le_add (ha q) (hb q))⟩

theorem SmoothTest.mul (hv : SmoothTest v) (c : ℝ) : SmoothTest (c • v) := by
  obtain ⟨B, hb⟩ := hv.2
  refine ⟨contDiff_const.mul hv.1, |c| * B, fun q => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hb q) (abs_nonneg _)

theorem SmoothTest.chordLog (hρ : 0 < ρ) (z : Point 2) : SmoothTest (Source.chordLog ρ z) := by
  let f (r : ℝ) := log (1 - r / (4 * (1 + ρ)))
  have hf : ContinuousOn f (Icc (0 : ℝ) 4) := by
    refine (continuousOn_const.sub (continuousOn_id.div_const _)).log fun r hr => ?_
    change 1 - r / (4 * (1 + ρ)) ≠ 0
    exact (sub_pos.mpr ((div_lt_one (by positivity)).mpr
      (by linarith only [hρ, hr.2]))).ne'
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨chordLog_smooth hρ z, B, fun q => by
    rw [← Real.norm_eq_abs]
    exact hB _ (chord_mem z q)⟩

theorem SmoothTest.direction (hρ : 0 < ρ) (z : Point 2) :
    SmoothTest (Cap.direction ρ z) :=
  (SmoothTest.const _).add ((SmoothTest.chordLog hρ 0).sub (SmoothTest.chordLog hρ z))

theorem roundLog_exp (hd : d ≠ 0) (hT : 0 < T) (v : Point 2 → ℝ) :
    roundLog d (fun q => T * exp (-d * v q)) =
      fun q => base q - log T / d + v q := by
  funext q
  rw [roundLog, log_mul hT.ne' (exp_pos _).ne', log_exp]
  field_simp
  ring

theorem round_direction (v : Point 2 → ℝ) (hv : SmoothTest v) (r a : ℝ) :
    Round (fun q => base q + a + r * v q) := by
  have he : (fun q => base q + a + r * v q) - base = (fun _ => a) + r • v := by
    funext q
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [Round, he]
  exact (SmoothTest.const a).add (hv.mul r)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
