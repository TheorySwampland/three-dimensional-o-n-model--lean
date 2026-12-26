module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Geometry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Far

/-! Bounded shifts are absorbed by the relative radius on the outward return. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Critical.Interaction Collision Filter QFTInfra.Foundation
open Pole (axis)
variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Γ : Ring.Gauge}
    {Δ ε : ℝ} {q : Cycle}

theorem estimate_far_at (h : SelectedAt ν S z μ Γ q)
    (k : ℕ) (x : Point 2) (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in q.far, ∀ X Y : List (Point 2), X.length = k → Y.length = k →
      (∀ a ∈ X, ‖a‖ ≤ B) → (∀ a ∈ Y, dist a (x + R • axis 1) ≤ B) →
      Estimate q.main ν z X Y (Γ.radial R ^ k * unitReading μ k)
        (Γ.radial R ^ k * ε) := by
  have hn : 0 ≠ axis 1 := (norm_pos_iff.mp (by rw [Pole.axis_norm]; exact one_pos)).symm
  have hu : reading μ k 0 (axis 1) = unitReading μ k := by
    rw [h.toSnapshot.radial k hn, show radius (0 - axis 1) = 1 by
      simp [radius, axis, Pi.single_apply], one_smul]
    rfl
  obtain ⟨δ,hδ,hc⟩ := h.outer k hn hε
  rw [hu] at hc
  filter_upwards [hc,(eventually_gt_atTop ((1+B+‖x‖)/δ)).filter_mono q.far_le]
    with R hR hB X Y hx hy hX hY
  refine ⟨1,one_pos,?_⟩
  intro P N hi hp hN
  obtain ⟨u,rfl,hu⟩ := Cloud.Close.enumerate hp hx
  obtain ⟨v,rfl,hv⟩ := Cloud.Close.enumerate hN hy
  have hsmall := (div_lt_iff₀ hδ).mp hB
  refine hR u v hi ?_ ?_
  · intro i
    obtain ⟨a,ha,hd⟩ := hu i
    rw [smul_zero]
    refine (dist_triangle _ a _).trans_lt ?_
    rw [dist_zero_right]
    exact (add_le_add hd.le (hX a ha)).trans_lt
      ((le_add_of_nonneg_right (norm_nonneg x)).trans_lt hsmall)
  · intro i
    obtain ⟨a,ha,hd⟩ := hv i
    refine (dist_triangle _ (x + R • axis 1) _).trans_lt ?_
    rw [dist_add_self_left]
    exact (add_le_add ((dist_triangle _ a _).trans (add_le_add hd.le (hY a ha))) le_rfl).trans_lt
      hsmall

theorem estimate_far (h : Selected ν S z μ Δ q)
    (k : ℕ) (x : Point 2) (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in q.far, ∀ X Y : List (Point 2), X.length = k → Y.length = k →
      (∀ a ∈ X, ‖a‖ ≤ B) → (∀ a ∈ Y, dist a (x + R • axis 1) ≤ B) →
      Estimate q.main ν z X Y (Ring.factor Δ R ^ k * unitReading μ k)
        (Ring.factor Δ R ^ k * ε) :=
  estimate_far_at h.general k x B hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
