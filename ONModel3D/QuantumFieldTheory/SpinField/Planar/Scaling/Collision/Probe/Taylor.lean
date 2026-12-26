module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Terms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Taylor.Lift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Expansion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Compare.Mark
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Error
import Mathlib.Tactic.FieldSimp

/-! A common quadratic remainder covers the empty reading and its
one-site probe. The remote weight cancels against the projection
normalization before the coefficient vectors are bounded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Filter
open Cloud (Stage cluster cluster_le mesh_limit)
open Collision.Ring (Stack factor)
open Collision.Projection (Reading base main coefficient unit)
open Collision.Evolution (Budget size size_nonneg)
open Replica.Free (Legs)

theorem Difference.taylor {W : Peak.Windows} {n : ℕ} {F H : Reading} {t E : ℝ}
    (hd : Difference W n F H t E) : Taylor W n F H t (2 * E) := by
  constructor
  · have he := hd [] [] .empty
    rw [sub_sub]
    exact he.trans (le_mul_of_one_le_left ((abs_nonneg _).trans he) (by norm_num))
  unfold read
  rw [← Ring.avg_const_mul, ← Ring.avg_add, ← Ring.avg_sub]
  refine Ring.abs_avg_le_of_forall fun i hi => ?_
  unfold mark
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact abs_sum_bool fun c => hd _ _ (.site i hi c)

private def slot (P N : Legs) : Reading →ₗ[ℝ] ℝ where
  toFun F := F P N
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cancel_at {M C R : ℝ} (hM : 0 < M) (hC : 0 < C) (hr : 0 < R)
    (Γ : Ring.Gauge) (t : ℝ) (k : ℕ) {v w : ℝ × ℝ} (hv : size v ≤ M) (hw : size w ≤ M) :
    2 * (coefficient k / Projection.unitAt Γ R k *
      (2 * size v * (2 * size w * (C * Projection.unitAt Γ R k * t^2)))) ≤
        8 * coefficient k * M^2 * C * t^2 := by
  have hu := Projection.unit_pos_at Γ hr k
  have hc := Projection.coefficient_pos k
  have hn := size_nonneg w
  calc
    _ ≤ 2 * (coefficient k / Projection.unitAt Γ R k *
        (2 * M * (2 * M * (C * Projection.unitAt Γ R k * t^2)))) := by gcongr
    _ = _ := by field_simp; ring

private theorem cancel {M C R : ℝ} (hM : 0 < M) (hC : 0 < C) (hr : 0 < R)
    (Δ t : ℝ) (k : ℕ) {v w : ℝ × ℝ} (hv : size v ≤ M) (hw : size w ≤ M) :
    2 * (coefficient k / unit Δ R k *
      (2 * size v * (2 * size w * (C * unit Δ R k * t^2)))) ≤
        8 * coefficient k * M^2 * C * t^2 :=
  cancel_at hM hC hr (Ring.homogeneous Δ) t k hv hw

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem taylor {Q : Budget ν z Δ} (W : Peak.Windows) (k : ℕ)
    (hc : factor Δ W.r ≤ Q.C) (hQ : 1 ≤ Q.T) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R t : ℝ}, 10 ≤ R → Q.M * |t| ≤ 1/16 →
      ∀ᶠ a in (cluster : Filter Stage), ∀ v w : ℝ × ℝ, size v ≤ M → size w ≤ M →
        Taylor W a.2 (main ν z Δ (base W t) k R v w a)
          (main ν z Δ Stack.empty k R v w a) t (C * t^2) := by
  obtain ⟨C, hC, he⟩ := expansion (Q := Q) W k hc hQ
  have hcoef := Projection.coefficient_pos k
  refine ⟨8 * coefficient k * M^2 * C, by positivity, ?_⟩
  intro R t hr ht
  have hR : 0 < R := by linarith only [hr]
  filter_upwards [(mesh_limit.mono_left cluster_le).eventually (he hr ht),
    lift_difference ν z Δ (base W t) Stack.empty k hR W] with a ha hl v w hv hw
  have hd : Difference W a.2 (main ν z Δ (base W t) k R v w a)
      (main ν z Δ Stack.empty k R v w a) t
      (coefficient k / unit Δ R k * (2 * size v * (2 * size w * (C * unit Δ R k * t^2)))) := by
    intro P N hp
    let L := slot P N
    let J := L + t • L.comp (applyMap W a.2)
    exact hl v w L J _ fun U V hUV => ha hUV P N hp
  have hb := cancel hM hC hR Δ t k hv hw
  exact ⟨hd.taylor.1.trans hb, hd.taylor.2.trans hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
