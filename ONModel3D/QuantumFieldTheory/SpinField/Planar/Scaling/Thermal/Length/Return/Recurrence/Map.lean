module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Recurrence.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Kernel.Close

/-! One realization of the central normalized law suffices. The tail
used to evaluate its point kernel can be chosen after the physical
return filters. There is no mesh transport between different rows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (Cycle reading)
open Infrared (zoom)
open Reheat (profile)
open IntegerCharge.Growth.Return (Visits Reads)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {U W : Tail}
  {F : Tail → FieldLaw 2} {D c : ℝ} {s : Schedule D} {q : Cycle}

theorem returns_map_on {V : ℕ → Tail} {L : Filter ℕ} {r : ℕ → ℝ}
    (h : Snapshot ν S z (normalized (F W)) U)
    (hm : ∀ k : ℕ, ∀ x y : Point 2, x ≠ y →
      MixedLimit (normalized (F W)) k x y (reading (normalized (F W)) k x y))
    (h₁ : 0 < profile (F W) 1)
    (hv : ∀ i, Tendsto (Recurrence.test F i ∘ V) L (𝓝 (Recurrence.test F i W)))
    (hr : ∀ n, 0 < r n)
    (hp : ∀ n, 0 < profile (F W) (r n))
    (hz : ∀ n, zoom (F W) (profile (F W)) (r n) = normalized (F (V n))) :
    ReturnsWith U ν z (normalized (F W)) (fun u => (profile (F W) 1)⁻¹ * profile (F W) u)
      (map r L) := by
  intro k x y hxy ε he
  obtain ⟨δ, hδ, hwin⟩ := Recurrence.uniform_bumps hv (hm k x y hxy) (half_pos he)
  refine ⟨δ / 2, half_pos hδ, eventually_map.mpr ?_⟩
  filter_upwards [hwin] with n hn X Y hd hX hY
  rw [list_ofFn]
  refine Recurrence.relative h₁ (hr n) (hp n) hδ he ?_ hX hY
    (fun _ hη => close_kernel_on h (Cloud.nodup_ofFn_append.mp hd) hη)
  rw [hz n]
  exact hn

/-- The two physical shifts use the same central window limit. -/
theorem Family.both_on (h : Family s F) (hc : 0 < c) (hd : Density D c)
    (he : Visits middle q) (ht : ∀ i, Reads q (Recurrence.test F i))
    (hμ : Snapshot ν S z (normalized (F q.main)) U)
    (hm : ∀ k : ℕ, ∀ x y : Point 2, x ≠ y →
      MixedLimit (normalized (F q.main)) k x y (reading (normalized (F q.main)) k x y)) :
    let P := F q.main
    let g := fun u => (profile P 1)⁻¹ * profile P u
    ReturnsWith U ν z (normalized P) g (q.radial : Filter ℝ) ∧
      ReturnsWith U ν z (normalized P) g q.far := by
  have h₁ := hc.trans_le (h.profile_one hd q.main)
  have hin := h.down hc hd (q := q) he.centre
  have hout := h.up hc hd (q := q) he.centre
  constructor
  · rw [Cycle.radial, Ultrafilter.coe_map]
    exact returns_map_on (V := q.down) hμ hm h₁ (fun i => (ht i).inward)
      NonGaussian.Harmonic.Spatial.unit_pos
      (fun n => (lt_min hc (by positivity)).trans_le (hin n).1) (fun n => (hin n).2)
  · exact returns_map_on (V := q.up) (r := fun n => (2 : ℝ)^n) hμ hm h₁
      (fun i => (ht i).outward) (pow_pos zero_lt_two)
      (fun n => (lt_min hc (by positivity)).trans_le (hout n).1) (fun n => (hout n).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
