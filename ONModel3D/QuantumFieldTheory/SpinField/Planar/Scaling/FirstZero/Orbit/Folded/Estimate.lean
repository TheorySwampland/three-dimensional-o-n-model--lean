module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Estimate.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Positive

/-! Average the uniform channel error on the same stage as the
exterior samples. Positivity of the initial folded reading bounds
the empty-stack reading from below. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage packet_points points)
open Collision.Evolution (Band Ensemble Average Fresh channel)
open Degree (Fits Separated folded folded_bound folded_average)
open Replica.Free (Legs)
open Collision.Ring (Stack)

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem estimate_at (U : Tail) (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (z : UnitFn)
    {A : Band} {P N : List (Point 2)}
    (hf : Fits A P N) (hs : Separated A P N) {D : Ensemble} (hd : Average D)
    {v : ℝ × ℝ} {c ε : ℝ}
    (he : ∀ᶠ a in (stage U : Filter Stage), ∀ {p n : Legs},
      Fresh A false c a.2 p n → p.length + n.length ≤ P.length + N.length →
      |Evolution.value D ν z false 0 (1,1) a p n - channel ν z Stack.empty false 0 v a p n| ≤ ε) :
    ∀ᶠ a in (stage U : Filter Stage), -ε ≤ folded ν z Stack.empty a P N v := by
  filter_upwards [he, fresh U hf hs c, ((packet_points P).mono (cluster_le U)).prob,
    ((packet_points N).mono (cluster_le U)).prob] with a ha hu hP hN
  have hb := folded_bound hP hN (ε := ε) (F := Evolution.value D ν z false 0 (1,1) a)
    (G := channel ν z Stack.empty false 0 v a) (fun p n hp hn σ τ =>
      ha (hu p n hp hn σ τ) (by
        simp only [Replica.Probe.assign_length, hp.length_eq, hn.length_eq, points, List.length_map,
          le_refl]))
  rw [folded_average] at hb
  change |Cloud.sum D (fun S => folded ν z S a P N (1,1)) - folded ν z Stack.empty a P N v| ≤ ε at hb
  have hpos : 0 ≤ Cloud.sum D (fun S => folded ν z S a P N (1,1)) :=
    (hd.const 0).symm.trans_le (hd.mono fun S _ => Degree.positive_at hν z S a P N)
  linarith only [hpos, (abs_le.mp hb).2]

theorem estimate (U : Tail) (h : Regular ν z Δ) {A : Band} {P N : List (Point 2)}
    (hf : Fits A P N) (hs : Separated A P N) {D : Ensemble} (hd : Average D)
    {v : ℝ × ℝ} {c ε : ℝ}
    (he : ∀ᶠ a in (stage U : Filter Stage), ∀ {p n : Legs},
      Fresh A false c a.2 p n → p.length + n.length ≤ P.length + N.length →
      |Evolution.value D ν z false 0 (1,1) a p n - channel ν z Stack.empty false 0 v a p n| ≤ ε) :
    ∀ᶠ a in (stage U : Filter Stage), -ε ≤ folded ν z Stack.empty a P N v :=
  estimate_at U h.free z hf hs hd he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded
