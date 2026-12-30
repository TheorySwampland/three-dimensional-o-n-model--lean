module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Surrogate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Apply the exponential comparison at each matching pair of
words and integrate its two error terms under the pair weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reference (entries Homogeneous)
open Network.Eliminate.Origin.Point.Trim (clip)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

local notation "Test₀" => Stress.Fixed.Gap.Report.Test

namespace Setting

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n r b ℓ d : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

variable {h : Reported ν p P κ δ} {a M D : ℝ} {ξ : Word A R → Word A R → ℝ}
    (s : Setting h ℓ m r n R u t a M)

include s

theorem surrogate_error (hD : 0 ≤ D) (hξ : Admissible p m r n D ξ) :
    payment ξ (fun x z =>
      ∫ σ, loss (contrast ν p P u t x z σ - surrogate ν p P u t n ℓ M x z σ) ∂draw ν p P u t x z) ≤
      2 * (D * (countBox R * costBound R a)) := by
  refine (payment_mono hξ.nonneg (fun x z hx => s.surrogate_loss (hξ.outer x z hx))).trans ?_
  rw [payment_add,two_mul]
  exact add_le_add (s.left_error hD hξ) (s.right_error hD hξ)

theorem surrogate_prediction (hD : 0 ≤ D) (hξ : Admissible p m r n D ξ) :
    payment ξ (fun x z => |(∫ σ, surrogate ν p P u t n ℓ M x z σ ∂draw ν p P u t x z) -
      (windowField (Tier.layers h) (3*ℓ) n x - windowField (Tier.layers h) (3*ℓ) n z)|) ≤
      4 * sumBound R M * (D * (countBox R * costBound R a)) := by
  refine (payment_mono hξ.nonneg (fun x z _ => s.surrogate_predict x z)).trans ?_
  rw [payment_add]
  refine (add_le_add (s.left_prediction hD hξ) (s.right_prediction hD hξ)).trans ?_
  have ha := le_mul_of_one_le_left s.cost_nonneg (countBox_one R)
  have he := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ha (zero_le_one.trans s.one)) hD
  linarith only [he]

theorem pair_excess {x z : Word A R} (hx : ∀ j ∉ box r, Carrier.extend x j = Carrier.extend z j) :
    excess (windowField (Tier.layers h) (3*ℓ) n x - windowField (Tier.layers h) (3*ℓ) n z -
      Real.log (entries p (box R) x / entries p (box R) z)) ≤
    |(∫ σ, surrogate ν p P u t n ℓ M x z σ ∂draw ν p P u t x z) -
      (windowField (Tier.layers h) (3*ℓ) n x - windowField (Tier.layers h) (3*ℓ) n z)| +
    2*(1+2*(2*sumBound R M)) *
      ∫ σ, loss (contrast ν p P u t x z σ - surrogate ν p P u t n ℓ M x z σ) ∂draw ν p P u t x z := by
  have := s.draw_probability x z
  have he : ∀ j ∉ box u, Carrier.extend x j = Carrier.extend z j :=
    fun j hj => hx j fun hj' => hj (Critical.Cut.box_subset (by have := s.inner; omega) hj')
  have hq := div_pos (h.entries_pos (box R) x) (h.entries_pos (box R) z)
  have hj := excess_mean (mul_nonneg zero_le_two (zero_le_one.trans s.one))
    (s.surrogate_test x z) (contrast_measurable h u t x z) hq (draw_exp h s.full t he)
  refine (excess_shift _ _).trans (add_le_add ?_ hj)
  rw [sub_sub_sub_cancel_right,abs_sub_comm]

theorem total_excess (hD : 0 ≤ D) (hξ : Admissible p m r n D ξ) :
    payment ξ (fun x z => excess (windowField (Tier.layers h) (3*ℓ) n x -
      windowField (Tier.layers h) (3*ℓ) n z - Real.log (entries p (box R) x / entries p (box R) z))) ≤
      D * (24 * sumBound R M * (countBox R * costBound R a)) := by
  refine (payment_mono hξ.nonneg (fun x z hx => s.pair_excess (hξ.outer x z hx))).trans ?_
  rw [payment_add,payment_scale]
  have hc : 0 ≤ 2*(1+2*(2*sumBound R M)) := by linarith only [s.one]
  refine (add_le_add (s.surrogate_prediction hD hξ)
    (mul_le_mul_of_nonneg_left (s.surrogate_error hD hξ) hc)).trans ?_
  have ha := le_mul_of_one_le_left
    (mul_nonneg hD (mul_nonneg (zero_le_one.trans (countBox_one R)) s.cost_nonneg)) s.one
  linarith only [ha]

theorem trial {ε : ℝ} (hε : 0 < ε)
    (he : 24 * sumBound R M * (countBox R * costBound R a) ≤ ε^2) :
    Trial p (Tier.layers h) (3*ℓ) m r n R ε := by
  intro D hD ξ hn hx hz hr
  have hd := zero_le_one.trans hD
  have hξ : Admissible p m r n D ξ := ⟨hn,fun x z hh => outer_letters (hx x z hh),hz,hr⟩
  exact hξ.markov hd hε _ ((s.total_excess hd hξ).trans (mul_le_mul_of_nonneg_left he hd))

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
