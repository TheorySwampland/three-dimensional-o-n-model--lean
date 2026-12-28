module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Probe
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Probe
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Probe

/-! At each sampled triple both projections are evaluated at the same
temperature. The local coefficient depends on the mesh index. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Filter Collision NonGaussian QFTInfra.Foundation
open Cloud (Stage spot points)
open FirstZero.Return (Tail)
open FirstZero.Orbit (stage stage_le)
open FirstZero.Orbit.Leg (near_spots)
open Pole (sample)
open Replica.Free (Dose)
open scoped Topology

variable {U : Tail} {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {H R ζ h B L ε : ℝ} {d : ℕ}
    {X Y P N : List (Point 2)} {v : Point 2} {J : Collision.Odd.Coefficient}

theorem SourceAt.probe_le (hs : SourceAt U ν z Γ H R ζ h B d X Y L)
    (halong : (U.val : Filter ℕ) ≤ Γ.net) (hv : 0 < ‖v‖)
    (hJ : ∀ᶠ n : ℕ in Γ.net, ∀ {P N L}, Collision.Odd.SourceAt (ν n) z Γ H R ζ h B d n P N L →
      ∀ {p q w}, Collision.Odd.Near n ‖v‖ p q w →
        |Collision.Odd.averageTripleAt Ring.Stack.empty (ν n) z n Γ B P N ‖v‖ p q w - L * J n ‖v‖ p q w| ≤ ε) :
    ∀ᶠ a in (stage U : Filter Stage), |probeAt ν z Γ B X Y v a - L * sample J v a| ≤ ε := by
  have ht : Tendsto Prod.snd (stage U : Filter Stage) Γ.net :=
    ((tendsto_snd.mono_left curry_le_prod).mono_left (stage_le U)).mono_right halong
  filter_upwards [hs, ht.eventually hJ, near_spots U hv]
    with a ha hn hnear
  unfold probeAt sample
  exact Pole.spot_le fun p hp => Pole.spot_le fun q hq => Pole.spot_le fun w hw =>
    hn ha (hnear p hp q hq w hw)

/-- The inner windows can be chosen separately in each copy. Only
the exterior words must be sampled using the canonical windows. -/
theorem tendsto_raw_of_on (T : Tail) {A B C D : Stage → List Dose} {U V W Z : List (Point 2)}
    (h₁ : ∀ p ⊆ P, ∀ q ⊆ N, Tendsto
      (fun a : Stage => (Cloud.table (ν a.2) z a.2 (A a ++ points p a) (B a ++ points q a)).re)
      (stage T : Filter Stage) (𝓝 (joint T ν z (U ++ p) (V ++ q))))
    (h₂ : ∀ p ⊆ P, ∀ q ⊆ N, Tendsto
      (fun a : Stage => (Cloud.table (ν a.2) z a.2 (C a ++ points p a) (D a ++ points q a)).re)
      (stage T : Filter Stage) (𝓝 (joint T ν z (W ++ p) (Z ++ q)))) :
    Tendsto (fun a : Stage => Collision.Odd.raw (ν a.2) z a.2 (A a) (B a) (C a) (D a) (points P a) (points N a))
      (stage T : Filter Stage) (𝓝 (Collision.Odd.blend (joint T ν z) U V W Z P N)) := by
  simp only [Collision.Odd.raw, points, Collision.Odd.blend_exterior_map]
  unfold Collision.Odd.blend
  refine Tendsto.div_const (tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun τ _ => ?_) _
  exact (h₁ _ (Collision.Odd.tags_assign_subset true P σ) _ (Collision.Odd.tags_assign_subset true N τ)).mul
    (h₂ _ (Collision.Odd.tags_assign_subset false P σ) _ (Collision.Odd.tags_assign_subset false N τ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
