module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Estimate.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Band
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Positive

/-! Every stack gives a nonnegative folded reading at the initial
weights. A common error on all sampled exterior words therefore
controls the negative part of the final empty-stack reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree

open Filter QFTInfra.Foundation
open Cloud (Stage cluster cluster_le packet_points points)
open Collision.Evolution (Band Ensemble Average Fresh value channel)
open Replica.Free (Legs)
open Collision.Ring (Stack)

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem estimate (h : Regular ν z Δ) {A : Band} {P N : List (Point 2)}
    (hf : Fits A P N) (hs : Separated A P N) {D : Ensemble} (hd : Average D)
    {v : ℝ × ℝ} {c ε : ℝ}
    (he : ∀ᶠ a in (cluster : Filter Stage), ∀ {p n : Legs},
      Fresh A false c a.2 p n → p.length + n.length ≤ P.length + N.length →
      |value D ν z false 0 (1,1) a p n - channel ν z Stack.empty false 0 v a p n| ≤ ε) :
    ∀ᶠ a in (cluster : Filter Stage), -ε ≤ folded ν z Stack.empty a P N v := by
  filter_upwards [he, fresh hf hs c, ((packet_points P).mono cluster_le).prob,
    ((packet_points N).mono cluster_le).prob] with a ha hu hP hN
  have hb := folded_bound hP hN (ε := ε) (F := value D ν z false 0 (1,1) a)
    (G := channel ν z Stack.empty false 0 v a) (fun p n hp hn σ τ =>
      ha (hu p n hp hn σ τ) (by
        simp only [Replica.Probe.assign_length, hp.length_eq, hn.length_eq, points, List.length_map,
          le_refl]))
  rw [folded_average] at hb
  change |Cloud.sum D (fun S => folded ν z S a P N (1,1)) - folded ν z Stack.empty a P N v| ≤ ε at hb
  have hpos : 0 ≤ Cloud.sum D (fun S => folded ν z S a P N (1,1)) :=
    (hd.const 0).symm.trans_le (hd.mono fun S _ => positive h S a P N)
  linarith only [hpos, (abs_le.mp hb).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree
