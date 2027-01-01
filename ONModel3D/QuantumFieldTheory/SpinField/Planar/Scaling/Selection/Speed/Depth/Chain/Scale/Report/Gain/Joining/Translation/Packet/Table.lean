module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Monomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Law
import Mathlib.Tactic.Positivity

/-! A common local magnetic table turns a uniform wordwise coefficient difference into the same bound after averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {T T' : Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

open Reflect.Readout (Reads)
open UniqueCFT.Observation
variable {V L : Finset Site} {F : Test A}

open MeasureTheory
variable [MeasurableSingletonClass A]

theorem scan_distance {p q : Letters A} {f g : (Site → A) → ℂ → ℂ}
    (hp : ∀ x, entries p L x = entries q L x)
    (hf : DependsOn f (L : Set Site)) (hg : DependsOn g (L : Set Site))
    (ha : ∀ x, AnalyticAt ℂ (f x) 0) (hb : ∀ x, AnalyticAt ℂ (g x) 0)
    (h : ∀ x, |jet (f x) i - jet (g x) i| ≤ E) :
    |jet (scan p f) i - jet (scan q g) i| ≤ E := by
  rw [scan_eq p hf,scan_eq q hg,jet_sum univ (fun x z => (entries p L x:ℂ) * f (Translation.complete L x) z) (fun _ _ => analyticAt_const.mul (ha _)),
    jet_sum univ (fun x z => (entries q L x:ℂ) * g (Translation.complete L x) z) (fun _ _ => analyticAt_const.mul (hb _)),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ x, entries q L x * E := by
      refine sum_le_sum fun x _ => ?_
      have hx : 0 ≤ entries q L x := measureReal_nonneg
      rw [hp,jet_const,jet_const,← mul_sub,abs_mul,abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_left (h _) hx
    _ = E := by rw [← sum_mul,Meet.Reading.total,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
