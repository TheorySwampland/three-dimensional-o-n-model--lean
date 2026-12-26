module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Plane.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Factor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! Opposite signs remain separated on a common neighborhood of the
lists. A factorial majorant therefore bounds the reflected exterior
uniformly, including near repetitions within a sign. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Collision QFTInfra.Foundation
open Return (Tail)
open Cloud (Close Exterior)
open Collision.Ring (Wall)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Γ : Ring.Gauge} {Δ : ℝ} {U : Tail}
    {w : Wall} {X Y : List (Point 2)}

theorem close_joint_bound_at (h : SampleAt ν S z μ Γ U) (hd : X.Disjoint Y) :
    ∃ M : ℝ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ A B, Close δ A X → Close δ B Y →
      |joint U ν z A B| ≤ M := by
  obtain ⟨δ,hδ,hs⟩ := Cloud.close_gap hd
  have hc := Γ.positive hδ
  refine ⟨(X.length.factorial : ℝ) * Γ.radial δ ^ X.length,
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hc _), δ, hδ, ?_⟩
  intro A B hA hB
  have he := hs A B hA hB
  have hab : A.Disjoint B := by
    intro p hp hq
    exact (lt_irrefl (0 : ℝ)) ((hδ.trans_le (he p hp p hq)).trans_eq (dist_self _))
  have hb (p) (hp : p ∈ A) (q) (hq : q ∈ B) : reading μ 1 p q ≤ Γ.radial δ * 1 := by
    have ht := he p hp q hq
    rw [mul_one, ← h.pair (dist_pos.mp (hδ.trans_le ht))]
    rw [dist_eq_norm] at ht
    exact h.control.decrease hδ (ht.trans (norm_le_radius _))
  rw [abs_of_nonneg (joint_nonneg_sep U h.toSeparatedBound hab)]
  simpa only [List.map_const', List.prod_replicate, one_pow, mul_one, hA.length_eq] using
    joint_weighted_power_sep h.toSnapshot hab (fun _ => Γ.radial δ) (fun _ => 1)
      (fun _ => hc.le) (fun _ => zero_le_one) hb

theorem exterior_bound_at (ho : Exterior w X Y) (h : SampleAt ν S z μ Γ U) (hd : X.Disjoint Y) :
    ∃ M : ℝ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ A B, Close δ A X → Close δ B Y →
      Exterior w A B → (A ++ B).Nodup → |outside U ν z w A B| ≤ M := by
  obtain ⟨M,hM,δ,hδ,hb⟩ := close_joint_bound_at h (ho.mirror_disjoint hd)
  refine ⟨M,hM,δ,hδ,?_⟩
  intro A B hA hB hAB he
  rw [outside, ← joint_of_nodup_on h.toSnapshot (hAB.mirror_nodup he)]
  exact hb _ _ ((hB.mirror w).append hA) ((hA.mirror w).append hB)

theorem close_joint_bound (h : Sample ν S z μ Δ U) (hd : X.Disjoint Y) :
    ∃ M : ℝ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ A B, Close δ A X → Close δ B Y →
      |joint U ν z A B| ≤ M :=
  close_joint_bound_at h.general hd

theorem exterior_bound (ho : Exterior w X Y) (h : Sample ν S z μ Δ U) (hd : X.Disjoint Y) :
    ∃ M : ℝ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ A B, Close δ A X → Close δ B Y →
      Exterior w A B → (A ++ B).Nodup → |outside U ν z w A B| ≤ M :=
  exterior_bound_at ho h.general hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
