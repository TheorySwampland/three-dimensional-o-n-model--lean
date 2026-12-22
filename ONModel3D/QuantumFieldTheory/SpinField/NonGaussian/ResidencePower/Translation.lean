module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Exchange
import Mathlib.Tactic.Abel

/-! At the ordinary arm only shifts by fixed sites occur. Keeping the
magnetic factor in the main term permits the same-sign triangle
to bound the error by a product of two one-visit coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY (evaluation freeState)
open Bridge Bridge.Arm Dipole
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
  (free_at_chi betaChi_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}

/-- Recenter at the first simple label. -/
theorem fourPoint_shift (hν : IsFreeBoundaryState betaChi ν) (x y b : Site) :
    fourPoint ν y y x b = visitMoment ν (y-x) (b-x) := by
  let f (σ : SpinConfiguration 2) :=
    XY.re (XY.point (σ (y-x)) ^ 2 / (XY.point (σ 0) * XY.point (σ (b-x))))
  have hf : Continuous f := XY.continuous_re.comp (by fun_prop : Continuous
    (fun σ : SpinConfiguration 2 =>
      XY.point (σ (y-x)) ^ 2 / (XY.point (σ 0) * XY.point (σ (b-x)))))
  have h := integral_translate x ν hf
  rw [(translationInvariant_iff _).mp (Threshold.state_of_free hν).stationary x] at h
  simpa only [visitMoment, fourPoint, f, shift, add_zero, add_sub_cancel, sq] using h.symm

/-- Bound the fixed three-point factor using only visits, without
a magnetic comparison between the two shells. -/
theorem fixed_factor (hν : IsFreeBoundaryState betaChi ν) (hp : IsVisit betaChi P)
    (x y : Site) :
    fourPoint ν y 0 x x ≤ P (x-y) * twoPoint ν x + twoPoint ν (y-x) * P x := by
  have hs := (Threshold.reflected hν).1
  rw [fourPoint_swap, fourPoint_shift hν, show (0 : Site) - y = x - y - x by abel,
    ← fourPoint_origin_eq_visitMoment hs.stationary hs.cubic,
    ← neg_sub x y, Threshold.twoPoint_eq, spinTwoPoint_neg hs.stationary,
    free_unique hν free_at_chi]
  have h := (hp.triangle x (x-y)).2
  have hG := spinTwoPoint_pos betaChi_pos x
  rw [background, div_le_iff₀ hG, add_mul, div_mul_cancel₀ _ hG.ne'] at h
  exact h

/-- A single sequence of sinks can be used for all fixed pairs. -/
structure Remote (ν : ProbabilityMeasure (SpinConfiguration 2)) (b : ℕ → Site) : Prop where
  escape : Tendsto b atTop cofinite
  shift : ∀ x : Site, Tendsto (fun n => twoPoint ν (b n - x) / twoPoint ν (b n)) atTop (𝓝 1)

theorem exists_remote (hν : IsFreeBoundaryState betaChi ν) : ∃ b, Remote ν b := by
  rw [free_unique hν free_at_chi]
  obtain ⟨b,hb,hs⟩ := exists_shift_sequence
  exact ⟨b, hb, fun x => hs (-x)⟩

variable {b : ℕ → Site}

theorem Remote.visit (hb : Remote ν b) (hν : IsFreeBoundaryState betaChi ν)
    (hp : IsVisit betaChi P) (x y : Site) :
    Tendsto (fun n => fourPoint ν y y x (b n) / twoPoint ν (b n))
      atTop (𝓝 (P (y-x))) := by
  have hi : Function.Injective (fun a : Site => a - x) := fun _ _ h => sub_left_inj.mp h
  have ht := (hp (y-x)).comp (hi.tendsto_cofinite.comp hb.escape)
  rw [← free_unique hν free_at_chi, ← Threshold.twoPoint_eq] at ht
  have h := ht.mul (hb.shift x)
  rw [mul_one] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have hx : 0 < twoPoint ν (b n - x) := by
    rw [free_unique hν free_at_chi]
    exact spinTwoPoint_pos betaChi_pos _
  simp only [Function.comp_apply, fourPoint_shift hν, div_mul_div_cancel₀ hx.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower
end
