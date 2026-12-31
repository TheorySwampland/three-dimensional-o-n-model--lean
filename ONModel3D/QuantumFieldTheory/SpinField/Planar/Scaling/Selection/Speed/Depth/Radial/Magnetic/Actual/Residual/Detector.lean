module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Row
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! On the center detector the clipping bias is as small as the
bounded-test bias at its fixed radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Filter Finset Reference Meet
open Chain.Scale.Report (gap distance strong)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Real (exp log)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {a w : ℕ → ℝ} {m b k : ℕ} {K : Channel b A} {v : Letters A}
    {p q : ℕ → ℤ → Letters A} {κ r L : ℝ}

open Meet.Reading (positive project Tests)
open Update (average)
open Update.Clip (Contrast average_lift average_sample actual)
open Reverse (center)

variable [TopologicalSpace A] [DiscreteTopology A] [Nonempty A] [BorelSpace A]
    {N S : ℕ} (D : Detector A X) (hN : D.sites ⊆ box N) (hS : N ≤ S)
    {P Q : Letters A}

theorem center_average (hp : ∀ U x, 0 < entries P U x) :
    center D hN hS (average hp S) = D.read P := by
  have he : (Test.tests A).cylinders.operator D (Test.sample P hp).law = D.read P := by
    rw [Detection.Cylinders.operator_apply,Reading.Sample.entries_eq]
    rfl
  rw [← he,Detection.Cylinders.operator_apply,Detector.eval,Reverse.center_apply]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := project (A := A) hN)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  change _ = (Test.sample P hp).law ((Test.tests A).word D.sites y) • _
  rw [(Test.tests A).split D.sites (box N) hN y,map_sum,sum_smul]
  refine sum_congr rfl fun x hx => ?_
  have hu : (Test.tests A).expand (box N) (Sensor.point x) = (Test.tests A).word (box N) x := by
    simp [Tests.expand,Sensor.point,ite_smul]
  rw [average_lift,average_sample,hu,(mem_filter.mp hx).2]

theorem bias {hp : ∀ U x, 0 < entries P U x} {hq : ∀ U x, 0 < entries Q U x}
    {t : ℕ} {ε : ℝ} (h : Contrast hp hq t ε) :
    ‖center D hN hS (Ray.clipped P Q hq S) - (D.read P - D.read Q)‖ ≤
      ε * (1+N)^t * Sensor.weight D hN := by
  have he : center D hN hS (Ray.clipped P Q hq S) - (D.read P - D.read Q) =
      center D hN hS (actual P hq S - average hp S) := by
    rw [actual,map_sub,map_add,center_average,center_average]
    abel
  rw [he,Reverse.center_apply,Sensor.weight,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,LinearMap.sub_apply,average_lift]
  exact mul_le_mul_of_nonneg_right
    (h.near S N hS (Sensor.point x) (fun y => by rw [Sensor.point]; split <;> simp)) (norm_nonneg _)

theorem precision (h : Linked l w m K v κ D p q) (hL : 0 < L) (r : ℝ) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ L*window (size D p q w m) s →
      ∀ S : ℕ, ∀ hS : N ≤ S,
      ‖center D hN hS (Ray.clipped (p s i) (q s i) (positive (h.source.floor s i) h.lower) S) -
        gap D p q s i‖ ≤ size D p q w m s^r := by
  obtain ⟨t,ht⟩ := contrast h hL (r+1)
  filter_upwards [ht,absorb h.positive (lt_add_one r) ((1+N)^t*Sensor.weight D hN)]
    with s hs ha i hi S hS
  refine (bias D hN hS (hs i hi)).trans ?_
  rw [mul_assoc,mul_comm]
  exact ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
