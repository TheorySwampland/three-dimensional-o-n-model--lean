module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Cells
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Mass

/-! Read every fixed window on one bridge. Windows of radius seven lie in the intact region, where the clocks of the joint readings and the clock centred at the terminal vertex are the same sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close

open MeasureTheory
open Bridge Threshold
open Bridge.Prediction (region mem_region)
open State (Arrival Window place plateau)
open Height.Wave (Space)
open StatisticalMechanics.PhaseDiagram (Pressure.box_mem_iff)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {M v n : ℕ}
  {f g w N φ ψ : Space → ℝ} {T : Finset Space} {χ : Space → Space → ℝ} {κ : ℝ}
  {b y : ↥S.box} {r : ↥S.box → ℝ}

/-- The unit of time at the current radius. -/
def unitTime (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) : ℝ :=
  ((2:ℝ)^v)^3 * Qualification.amplitude ν (2^v)

theorem unitTime_pos (hν : IsFreeBoundaryState betaChi ν) (v : ℕ) : 0 < unitTime ν v :=
  mul_pos (by positivity) (Qualification.amplitude_pos hν _)

/-- The clock of one fixed window. -/
def load (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (φ : Space → ℝ)
    (r : ↥S.box → ℝ) : ℝ :=
  (∑ y, φ (place v S.o y.val) * (S.q y - r y)) / unitTime ν v

theorem clocks_replicate (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
    (φ : Space → ℝ) (j : ℕ) (r : ↥S.box → ℝ) :
    Flow.clocks S ν v (List.replicate j φ) r = load S ν v φ r ^ j := by
  rw [Flow.clocks,List.map_replicate,List.prod_replicate]
  rfl

theorem Ready.near (h : S.Ready M v) (hM : 7 ≤ M) (hy : ‖place v S.o y.val‖ ≤ 7) : S.q y = 1 := by
  refine h.intact.clean y (mem_region.mpr ((Pressure.box_mem_iff _ _).mpr fun i => ?_))
  have hc := (PiLp.norm_apply_le (place v S.o y.val) i).trans hy
  have hp : (0:ℝ) < 2^v := by positivity
  rw [Arrival.place_flat,norm_div,Real.norm_of_nonneg hp.le,div_le_iff₀ hp,Real.norm_eq_abs,
    ← Int.cast_abs] at hc
  have hk : ((|(y.val-S.o) i| : ℤ):ℝ) ≤ ((M*2^v:ℕ):ℝ) := by
    refine hc.trans ?_
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    gcongr
    exact_mod_cast hM
  exact abs_le.mp (by exact_mod_cast hk)

theorem Ready.window (h : S.Ready M v) (hM : 7 ≤ M) (hφ : Window φ 7) (y : ↥S.box) :
    φ (place v S.o y.val) * (S.q y - r y) = φ (place v S.o y.val) * (1 - r y) := by
  by_cases hy : ‖place v S.o y.val‖ ≤ 7
  · rw [Ready.near h hM hy]
  · rw [hφ.outside _ (not_le.mp hy),zero_mul,zero_mul]

theorem Ready.load_nonneg (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν) (hM : 7 ≤ M)
    (hφ : Window φ 7) (hr : r ≤ 1) : 0 ≤ load S ν v φ r := by
  refine div_nonneg (Finset.sum_nonneg fun y _ => ?_) (unitTime_pos hν v).le
  rw [Ready.window h hM hφ]
  exact mul_nonneg (hφ.nonneg _) (sub_nonneg.mpr (hr y))

theorem Ready.load_mono (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν) (hM : 7 ≤ M)
    (hφ : Window φ 7) (hψ : Window ψ 7) (hr : r ≤ 1) (hl : ∀ x, φ x ≤ ψ x) :
    load S ν v φ r ≤ load S ν v ψ r := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) (unitTime_pos hν v).le
  rw [Ready.window h hM hφ,Ready.window h hM hψ]
  exact mul_le_mul_of_nonneg_right (hl _) (sub_nonneg.mpr (hr y))

theorem Ready.load_close (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν) (hM : 7 ≤ M)
    (hφ : Window φ 7) (hψ : Window ψ 7) (hN : Window N 7) (hr : r ≤ 1)
    (hl : ∀ x, |φ x - ψ x| ≤ κ * N x) :
    |load S ν v φ r - load S ν v ψ r| ≤ κ * load S ν v N r := by
  have hp := unitTime_pos hν v
  rw [load,load,load,← sub_div,abs_div,abs_of_pos hp,← mul_div_assoc,← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hp.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hy : 0 ≤ 1 - r y := sub_nonneg.mpr (hr y)
  rw [Ready.window h hM hφ,Ready.window h hM hψ,Ready.window h hM hN,← sub_mul,abs_mul,
    abs_of_nonneg hy,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hl _) hy

/-- The centred clock at the terminal vertex. -/
theorem Ready.load_centred (h : S.Ready M v) (hM : 7 ≤ M)
    (hc : Window (centred g w (place v S.o b.val)) 7) :
    load S ν v (centred g w (place v S.o b.val)) r = g (place v S.o b.val) * S.clock ν v w b r := by
  rw [load,Arrival.clock,← mul_div_assoc,Finset.mul_sum]
  refine congrArg (· / _) (Finset.sum_congr rfl fun y _ => ?_)
  rw [Ready.window h hM hc,centred,mul_assoc]
  congr 3
  rw [place,place,place,← smul_sub,sub_sub_sub_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close
end
