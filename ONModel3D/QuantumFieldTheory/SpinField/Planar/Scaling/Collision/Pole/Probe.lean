module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Smooth

/-! The projection coefficient is sampled at the same three sites
as the probe. On a sufficiently fine stage every choice in the three
supports satisfies the geometry of the lattice projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter NonGaussian QFTInfra.Foundation
open Cloud (Stage cluster spot smooth_spot cluster_le)
open Harmonic.Spatial (point)
open scoped Topology

def sample (J : Odd.Coefficient) (v : Point 2) (a : Stage) :=
  Cloud.sum (spot 0 a) fun p => Cloud.sum (spot 0 a) fun q => Cloud.sum (spot v a) fun w =>
    J a.2 ‖v‖ p q w

variable {ν : State} {z : UnitFn} {Δ H R ζ h B L ε : ℝ} {d : ℕ}
    {X Y : List (Point 2)} {v : Point 2} {J : Odd.Coefficient}

theorem tendsto_probe (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) (B : ℝ)
    (hd : ([0,0] ++ X).Disjoint ([v] ++ Y)) :
    Tendsto (probe ν z Δ B X Y v) (cluster : Filter Stage)
      (𝓝 (Odd.response ν z Δ B [0,0] [v] X Y / Ring.factor Δ ‖v‖)) :=
  Odd.tendsto_averageTriple h hg B ‖v‖ hd

private theorem spot_le {x : Point 2} {a : Stage} {F G : Site → ℝ}
    (hs : ∀ i ∈ (spot x a).support, |F i - L * G i| ≤ ε) :
    |Cloud.sum (spot x a) F - L * Cloud.sum (spot x a) G| ≤ ε := by
  rw [← Cloud.sum_const_mul, ← Cloud.sum_sub_fun, spot, Cloud.sum_cube]
  exact Ring.abs_avg_le_of_forall fun i hi => hs i (by rwa [spot, Cloud.cube_support])

private theorem near_spots (hv : 0 < ‖v‖) :
    ∀ᶠ a : Stage in (cluster : Filter Stage),
      ∀ p ∈ (spot 0 a).support, ∀ q ∈ (spot 0 a).support, ∀ w ∈ (spot v a).support,
        Odd.Near a.2 ‖v‖ p q w := by
  filter_upwards [((smooth_spot 0).located _ (by positivity : 0 < ‖v‖ / 8)).filter_mono cluster_le,
    ((smooth_spot v).located _ (half_pos hv)).filter_mono cluster_le] with a h₀ h₁ p hp q hq w hw
  have hd := h₁ w hw
  rw [dist_eq_norm] at hd
  have he := abs_lt.mp ((abs_norm_sub_norm_le (point a.2 w) v).trans_lt hd)
  exact ⟨hv, by simpa only [dist_zero_right] using (h₀ p hp).le,
    by simpa only [dist_zero_right] using (h₀ q hq).le,
    by linarith only [he.1], by linarith only [he.2, hv]⟩

theorem Source.probe_le (hs : Source ν z Δ H R ζ h B d X Y L) (hv : 0 < ‖v‖)
    (hJ : ∀ᶠ n : ℕ in atTop, ∀ {P N L}, Odd.Source ν z Δ H R ζ h B d n P N L →
      ∀ {p q w}, Odd.Near n ‖v‖ p q w →
        |Odd.averageTriple Ring.Stack.empty ν z n Δ B P N ‖v‖ p q w - L * J n ‖v‖ p q w| ≤ ε) :
    ∀ᶠ a in (cluster : Filter Stage), |probe ν z Δ B X Y v a - L * sample J v a| ≤ ε := by
  filter_upwards [hs, (Cloud.mesh_limit.mono_left cluster_le).eventually hJ, near_spots hv]
    with a ha hn hnear
  unfold probe sample
  exact spot_le fun p hp => spot_le fun q hq => spot_le fun w hw =>
    hn ha (hnear p hp q hq w hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
end
