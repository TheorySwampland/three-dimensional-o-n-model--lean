module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Probe
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Probe

/-! Evaluate both projections on the same sampled triple,
keeping the lattice coefficient independent of the exterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Filter Collision NonGaussian QFTInfra.Foundation
open Cloud (Stage spot smooth_spot)
open Return (Tail)
open Pole (probe sample)
open Harmonic.Spatial (point)
open scoped Topology

variable {U : Tail} {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Δ H R ζ h B L ε : ℝ} {d : ℕ}
    {X Y : List (Point 2)} {v : Point 2} {J : Odd.Coefficient}

theorem tendsto_probe_at (U : Tail) (h : SeparatedBound ν z) (Γ : Ring.Gauge) (B : ℝ)
    (hd : ([0,0] ++ X).Disjoint ([v] ++ Y)) :
    Tendsto (probeAt ν z Γ B X Y v) (stage U : Filter Stage)
      (𝓝 (responseAt U ν z Γ B [0,0] [v] X Y / Γ.rate ‖v‖)) :=
  tendsto_averageTriple_at U h Γ B ‖v‖ hd

theorem tendsto_probe (U : Tail) (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) (B : ℝ)
    (hd : ([0,0] ++ X).Disjoint ([v] ++ Y)) :
    Tendsto (probe ν z Δ B X Y v) (stage U : Filter Stage)
      (𝓝 (response U ν z Δ B [0,0] [v] X Y / Ring.factor Δ ‖v‖)) := by
  have _ := hg
  exact tendsto_probe_at U h.separated (Ring.homogeneous Δ) B hd

private theorem near_spots (U : Tail) (hv : 0 < ‖v‖) :
    ∀ᶠ a : Stage in (stage U : Filter Stage),
      ∀ p ∈ (spot 0 a).support, ∀ q ∈ (spot 0 a).support, ∀ w ∈ (spot v a).support,
        Odd.Near a.2 ‖v‖ p q w := by
  filter_upwards [((smooth_spot 0).located _ (by positivity : 0 < ‖v‖ / 8)).filter_mono (cluster_le U),
    ((smooth_spot v).located _ (half_pos hv)).filter_mono (cluster_le U)] with a h₀ h₁ p hp q hq w hw
  have hd := h₁ w hw
  rw [dist_eq_norm] at hd
  have he := abs_lt.mp ((abs_norm_sub_norm_le (point a.2 w) v).trans_lt hd)
  exact ⟨hv, by simpa only [dist_zero_right] using (h₀ p hp).le,
    by simpa only [dist_zero_right] using (h₀ q hq).le,
    by linarith only [he.1], by linarith only [he.2, hv]⟩

theorem SourceAt.probe_le (hs : SourceAt U ν z Γ H R ζ h B d X Y L)
    (halong : (U.val : Filter ℕ) ≤ Γ.net) (hv : 0 < ‖v‖)
    (hJ : ∀ᶠ n : ℕ in Γ.net, ∀ {P N L}, Odd.SourceAt ν z Γ H R ζ h B d n P N L →
      ∀ {p q w}, Odd.Near n ‖v‖ p q w →
        |Odd.averageTripleAt Ring.Stack.empty ν z n Γ B P N ‖v‖ p q w - L * J n ‖v‖ p q w| ≤ ε) :
    ∀ᶠ a in (stage U : Filter Stage), |probeAt ν z Γ B X Y v a - L * sample J v a| ≤ ε := by
  have ht : Tendsto Prod.snd (stage U : Filter Stage) Γ.net :=
    ((tendsto_snd.mono_left curry_le_prod).mono_left (stage_le U)).mono_right halong
  filter_upwards [hs, ht.eventually hJ, near_spots U hv]
    with a ha hn hnear
  unfold probeAt sample
  exact Pole.spot_le fun p hp => Pole.spot_le fun q hq => Pole.spot_le fun w hw =>
    hn ha (hnear p hp q hq w hw)

theorem Source.probe_le (hs : Source U ν z Δ H R ζ h B d X Y L) (hv : 0 < ‖v‖)
    (hJ : ∀ᶠ n : ℕ in atTop, ∀ {P N L}, Odd.Source ν z Δ H R ζ h B d n P N L →
      ∀ {p q w}, Odd.Near n ‖v‖ p q w →
        |Odd.averageTriple Ring.Stack.empty ν z n Δ B P N ‖v‖ p q w - L * J n ‖v‖ p q w| ≤ ε) :
    ∀ᶠ a in (stage U : Filter Stage), |probe ν z Δ B X Y v a - L * sample J v a| ≤ ε :=
  SourceAt.probe_le (Γ := Ring.homogeneous Δ) hs U.property hv hJ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
