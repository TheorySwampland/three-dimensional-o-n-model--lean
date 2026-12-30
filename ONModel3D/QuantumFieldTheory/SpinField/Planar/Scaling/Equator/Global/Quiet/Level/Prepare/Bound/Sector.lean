module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Bound.Center
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Removing a thin sector changes the preparation by at most a multiple
of the sector width times the square of the source strength. This is
a relative bound with respect to the original norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Set Real
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Recovery.Plane (future)
open scoped Topology

variable {Δ A s B : ℝ} {F : Point 2 → ℝ}

theorem Upper.masked {d : ℝ} (h : Upper d A F) (s : ℝ) : Upper d A (fun x => F x * mask s x) :=
  h.mul (mask_smooth s) (mask_nonneg s) (mask_le s)

private theorem ratio_estimate (hA : 1 ≤ A) (hs : 0 < s) (B : ℝ) :
    2 + ((2*(A*B))^2 + (A^2*(A*s*B)/(A^2*s))^2)/(2*rate) ≤
      A^2 * (2 + 5*B^2/(2*rate)) := by
  have hA' := zero_lt_one.trans_le hA
  have hh : A^2*(A*s*B)/(A^2*s) = A*B := by field_simp
  rw [hh]
  calc _ ≤ 2*A^2 + ((2*(A*B))^2 + (A*B)^2)/(2*rate) :=
        add_le_add (by nlinarith only [hA]) le_rfl
    _ = _ := by ring

def sectorCost (Δ : ℝ) : ℝ := 4 * exp ((2 + 5*(prepareScale Δ)^2/(2*rate))/2)

theorem sectorCost_pos (Δ : ℝ) : 0 < sectorCost Δ := mul_pos (by norm_num) (exp_pos _)

theorem sectorCost_sq (Δ : ℝ) :
    (sectorCost Δ)^2 = 16 * exp (2 + 5*(prepareScale Δ)^2/(2*rate)) := by
  rw [sectorCost,mul_pow,sq (exp _),← exp_add,add_halves]
  norm_num

variable {Q : FieldLaw 2} {c : ℝ} {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {X V : Lp ℝ 2 Q.toMeasure} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {b : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing b) (hl : Tendsto (fun n => law ν S z (b n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))

include hν hS ha hl hn in
theorem DensityReads.sector_error (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (h : Upper (3-Δ) A F)
    (hX : DensityReads hu (future.indicator F) X)
    (hV : DensityReads hu (future.indicator fun x => F x * mask s x) V)
    (hA : 1 ≤ A) (hs : 0 < s) (hs' : 4 * (A^2*s) ≤ 1)
    (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
    (hv : MemLp (fun w => exp (V w)) 2 Q.toMeasure) :
    ‖expVector hx - expVector hv‖ ≤ sectorCost Δ * (A^2*s) * ‖expVector hx‖ := by
  have hd : Δ ∈ Ioo (0:ℝ) (3/2) := ⟨hΔ.1,by linarith only [hΔ.2]⟩
  have hA' := zero_lt_one.trans_le hA
  have hB := prepareScale_pos Δ
  have hU := hX.split hd h (mask_smooth s) (mask_nonneg s) (mask_le s) hV
  have hUf := hU.measurable_future hd (h.mul
    (contDiffOn_const.sub (mask_smooth s)) (fun x => sub_nonneg.mpr (mask_le s x))
    (fun x => sub_le_self _ (mask_nonneg s x)))
  have he : ⇑V =ᵐ[Q.toMeasure] fun w => X w - (X-V) w := by
    filter_upwards [Lp.coeFn_sub X V] with w hw
    rw [hw,Pi.sub_apply,sub_sub_cancel]
  have hv' : MemLp (fun w => exp (X w - (X-V) w)) 2 Q.toMeasure := hv.ae_eq (he.fun_comp exp)
  have h' := project_error hν hS ha hl hn (mul_pos hA' hB) (mul_pos (mul_pos hA' hs) hB) hx hv'
    (hX.measurable_future hd h) hUf ((Lp.memLp X).integrable (by simp)) (hX.integral_zero hr)
    (hX.control hΔ hr h hA') (hU.tame hd hr (by positivity) (h.sector_lt hΔ hA' hs))
    (one_le_pow₀ hA) (by positivity) hs' (ratio_estimate hA hs _)
  have hcost := sectorCost_pos Δ
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [expVector_congr hv hv' he,mul_pow,mul_pow,sectorCost_sq]
  exact h'.trans_eq (by unfold expVector; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
end
