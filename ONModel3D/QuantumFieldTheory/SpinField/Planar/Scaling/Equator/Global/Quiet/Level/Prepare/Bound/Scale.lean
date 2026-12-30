module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.FieldSource
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Sector
import Mathlib.Tactic.Linarith

/-! The scale for the mean square and square exponential bounds is
uniform over all upper densities below the same multiple of the
spherical weight. The part in a thin angular sector gains its width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open Recovery.Plane (future)
open Sphere (envelope envelope_integrable)
open scoped Topology

variable {Δ A s : ℝ} {F : Point 2 → ℝ}

/-- A common majorant for the field and the trace readings. -/
def prepareScale (Δ : ℝ) : ℝ := √(size Δ + |∫ x, envelope Δ x| + 1)

theorem prepareScale_pos (Δ : ℝ) : 0 < prepareScale Δ :=
  sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (add_nonneg (size_nonneg _) (abs_nonneg _)) one_pos)

theorem prepareScale_sq (Δ : ℝ) :
    (prepareScale Δ)^2 = size Δ + |∫ x, envelope Δ x| + 1 :=
  sq_sqrt (add_nonneg (add_nonneg (size_nonneg _) (abs_nonneg _)) zero_le_one)

theorem size_lt_prepareScale (Δ : ℝ) : size Δ < (prepareScale Δ)^2 := by
  rw [prepareScale_sq]
  linarith only [abs_nonneg (∫ x, envelope Δ x)]

theorem Upper.indicate {d : ℝ} (h : Upper d A F) : Upper d A (future.indicator F) where
  smooth := h.smooth.congr fun _ hx => indicator_of_mem hx _
  nonneg x := by
    by_cases hx : x ∈ future
    · rw [indicator_of_mem hx]
      exact h.nonneg x
    rw [indicator_of_notMem hx]
  le x := by
    by_cases hx : x ∈ future
    · rw [indicator_of_mem hx]
      exact h.le x
    rw [indicator_of_notMem hx]
    exact (h.nonneg x).trans (h.le x)

theorem Upper.measurable (h : Upper (3-Δ) A F) : Measurable (future.indicator F) :=
  measurable_of_tendsto_metrizable' atTop (f := fun n => ⇑(h.cut n))
    (fun n => (h.cut n).continuous.measurable) (tendsto_pi_nhds.mpr h.exhaust.tendsto)

theorem Upper.energy_lt (hΔ : Δ ∈ Ioo (0:ℝ) 1) (h : Upper (3-Δ) A F) (hA : 0 < A) :
    energy Δ (future.indicator F) < (A * prepareScale Δ)^2 := by
  have hd : Δ ∈ Ioo (0:ℝ) (3/2) := ⟨hΔ.1,by linarith only [hΔ.2]⟩
  have hb (x) : |future.indicator F x| ≤ A * Sphere.weight (3-Δ) x := by
    rw [abs_of_nonneg (h.indicate.nonneg x)]
    exact h.indicate.le x
  have he := integral_mono (dominated_integrable hd h.measurable hb)
    ((envelope_integrable hd).const_mul (A^2)) (fun x => (le_norm_self _).trans (dominated_le hΔ.1 hb x))
  rw [integral_const_mul] at he
  rw [mul_pow,prepareScale_sq]
  refine he.trans_lt (mul_lt_mul_of_pos_left ?_ (sq_pos_of_pos hA))
  linarith only [le_abs_self (∫ x, envelope Δ x),size_nonneg Δ]

theorem Upper.sector_lt (hΔ : Δ ∈ Ioo (0:ℝ) 1) (h : Upper (3-Δ) A F) (hA : 0 < A) (hs : 0 < s) :
    energy Δ (future.indicator fun x => F x * (1 - mask s x)) < (A * s * prepareScale Δ)^2 := by
  have he := sector_energy hΔ hA.le h.indicate h.measurable hs.le
  have hi : (future.indicator fun x => future.indicator F x * (1 - mask s x)) =
      (future.indicator fun x => F x * (1 - mask s x)) := by
    funext x
    by_cases hx : x ∈ future
    · rw [indicator_of_mem hx,indicator_of_mem hx,indicator_of_mem hx]
    rw [indicator_of_notMem hx,indicator_of_notMem hx]
  rw [hi] at he
  rw [mul_pow]
  exact he.trans_lt (mul_lt_mul_of_pos_left (size_lt_prepareScale _) (sq_pos_of_pos (mul_pos hA hs)))

variable {Q : FieldLaw 2} {c : ℝ} {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {X : Lp ℝ 2 Q.toMeasure} (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (h : Upper (3-Δ) A F) (hX : DensityReads hu (future.indicator F) X) (hA : 0 < A)

include hΔ hr h hX hA

theorem DensityReads.control :
    Tame Q.toMeasure rate (A * prepareScale Δ) X :=
  hX.tame ⟨hΔ.1,by linarith only [hΔ.2]⟩ hr (mul_pos hA (prepareScale_pos Δ)) (h.energy_lt hΔ hA)

theorem DensityReads.exp_mem : MemLp (fun w => exp (X w)) 2 Q.toMeasure :=
  (hX.control hΔ hr h hA).exp_mem rate_pos (mul_pos hA (prepareScale_pos Δ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
end
