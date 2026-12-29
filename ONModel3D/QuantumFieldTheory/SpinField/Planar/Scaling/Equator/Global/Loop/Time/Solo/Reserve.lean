module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Reserve.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Weight.Small

/-! The power law on physical openings retains the full test up to
the cutoff. Averaging charges the angular error at its own opening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Reserve

open MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion
open UniqueCFT.Entropy.Sweep.Shoulder
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {β p x : ℝ}

open Plane (entropy)
open UniqueCFT.Selection.WingMotion (charge_nonneg)

theorem keep (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p) (hx : exp x ≤ 1) (t : ℝ) :
    signal (entropy ν) (q p (exp x)) t ≤ mix p (fun b => signal (entropy ν) (retain b) t) x := by
  have hs := Plane.strip hν
  obtain ⟨_,hi,he⟩ := Exchange.signal_mix hs hp hx (f := retain)
    (retain_measurable measurable_fst measurable_snd) (fun _ hb _ hθ => retain_bound hb hθ) t
  have hj := Profile.integrable hs (f := q p (exp x))
    (q_measurable measurable_const measurable_const measurable_id)
    (fun _ hθ => q_bound p (exp_pos x) hθ) t
  rw [he,signal]
  refine setIntegral_mono_on hj hi measurableSet_Ioo fun θ hθ => ?_
  exact mul_le_mul_of_nonneg_right (Weight.retain_le hp (exp_pos x) hθ.1)
    (mul_nonneg zero_le_two (charge_nonneg hs (exp_pos t)
      ⟨hθ.1,hθ.2.trans_le (half_le_self pi_pos.le)⟩))

theorem radius (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p) (hx : exp x ≤ 1/16) (t : ℝ) :
    signal (entropy ν) (q p (exp x)) t - pairLog (entropy ν) t -
      exp x * pairLog (entropy ν) t - 4 * mix p (fun b => error (entropy ν) b t) x ≤
        mix p (fun b => freeSlope (entropy ν) b t) x := by
  refine le_trans ?_ (lower_mix hν hp hx t)
  exact sub_le_sub (sub_le_sub (sub_le_sub (keep hν hp (hx.trans (by norm_num)) t)
    le_rfl) le_rfl) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Reserve
end
