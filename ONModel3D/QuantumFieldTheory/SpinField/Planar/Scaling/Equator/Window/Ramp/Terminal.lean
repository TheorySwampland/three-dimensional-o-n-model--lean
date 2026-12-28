module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A sufficient precision on the last available wall. Even the
crude volume estimate on susceptibility leaves a spare power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {c : Site}
    {J : Finset Site} {r : ℕ} {d : Rate} {N Z w : ℝ}

/-- An individual noisy spin compared with its true neighbours.
The dimensionless precision is s², so the physical noise scale is
the square root of susceptibility divided by s. -/
def PointBound (T : Table ν) (r : ℕ) (C : ℝ) : Prop :=
  ∀ (i : Site) (s : ℝ), 1 ≤ s → T.point i s ≤ C * Real.sqrt (susceptibility ν r) / s

def Rate.limit (d : Rate) (N : ℝ) := 1024 * d.C ^ 2 / N ^ d.α

theorem Ready.join (h : Ready d r w N) (hl : N ^ 2 ≤ Z) :
    d.limit Z + d.limit Z + 3 * d.C ^ 2 / N ^ d.α ≤ d.limit N := by
  have h1 : 0 < N ^ d.α := by linarith [h.power]
  have e : d.limit Z ≤ 1024 * d.C ^ 2 / (4 * N ^ d.α) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (h.growth hl)
  apply (add_le_add (add_le_add e e) le_rfl).trans
  unfold Rate.limit
  field_simp
  nlinarith [sq_nonneg d.C]

theorem Ready.last (h : Ready d r w N) :
    100 * (N ^ (4 * d.p)) ^ 2 *
      (d.C * (6 * N ^ (6 * d.p)) / N ^ (16 * d.p)) ≤ d.limit N := by
  have hn : 1 ≤ N := by linarith [h.two]
  have hp : 0 < N := by linarith
  have hc : 0 < d.C := by linarith [d.constant]
  have he : 0 < N ^ d.α := by linarith [h.power]
  have hd : N ^ d.α ≤ N ^ (2 * d.p) := (Real.rpow_le_self_of_one_le hn d.small).trans
    (le_self_pow₀ hn (by have := d.degree; omega))
  calc
    _ = 600 * d.C / N ^ (2 * d.p) := by
      rw [← pow_mul, show 16 * d.p = 4 * d.p * 2 + 6 * d.p + 2 * d.p by omega,
        pow_add, pow_add]
      field_simp
      ring
    _ ≤ 1024 * d.C ^ 2 / N ^ (2 * d.p) :=
      div_le_div_of_nonneg_right (by nlinarith [d.constant]) (by positivity)
    _ ≤ d.limit N := div_le_div_of_nonneg_left (by positivity) he hd

theorem Gap.terminal (g : Gap c r J) (T : Table ν) (hν : IsFreeBoundaryState betaChi ν)
    (ht : PointBound T r d.C) (h : Ready d r g.width N) (hl : (r : ℝ) ≤ N ^ (4 * d.p)) :
    g.error T (g.screen (N ^ (16 * d.p))) ≤ d.limit N := by
  have hn : 1 ≤ N := by linarith [h.two]
  have hc : 0 < d.C := by linarith [d.constant]
  have hp : 0 < N := by linarith
  have hr := (one_le_pow₀ hn).trans h.radius
  have hw := h.thick g.width_pos
  have hf := (g.face_count hr).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2) (by norm_num))
  apply (g.sum_point T hν hw _).trans
  calc
    _ ≤ ∑ _ ∈ g.face, d.C * Real.sqrt (susceptibility ν r) / N ^ (16 * d.p) :=
      sum_le_sum fun i _ => ht i _ (one_le_pow₀ hn)
    _ = (g.face.card : ℝ) * (d.C * Real.sqrt (susceptibility ν r) / N ^ (16 * d.p)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul hf (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mass ν hr hn hl) hc.le) (by positivity))
      (by positivity) (by positivity)).trans h.last

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp
end
