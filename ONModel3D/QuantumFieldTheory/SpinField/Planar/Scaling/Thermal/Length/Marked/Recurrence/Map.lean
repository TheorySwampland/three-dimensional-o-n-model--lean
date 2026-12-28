module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Kernel.Close

/-! Transport the central window test using only the good return
indices. No positivity or identification of a shifted law is used
outside the returning part of the filter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Critical Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open Infrared (zoom)
open Reheat (profile)
open Return (Path Snapshot ReturnsWith normalized close_kernel_on)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {U W : Tail}
  {F : Tail → FieldLaw 2}

theorem returns_map_on {V : ℕ → Tail} {L : Filter ℕ} {r : ℕ → ℝ}
    (h : Snapshot ν S z (normalized (F W)) U)
    (h₁ : 0 < profile (F W) 1)
    (hv : ∀ i, Tendsto (Return.Recurrence.test F i ∘ V) L
      (𝓝 (Return.Recurrence.test F i W)))
    (hr : ∀ n, 0 < r n)
    (hz : ∀ᶠ n in L, 0 < profile (F W) (r n) ∧
      zoom (F W) (profile (F W)) (r n) = normalized (F (V n))) :
    ReturnsWith U ν z (normalized (F W)) (fun u => (profile (F W) 1)⁻¹ * profile (F W) u)
      (map r L) := by
  intro k x y hxy ε he
  obtain ⟨δ,hδ,hw⟩ := Return.Recurrence.uniform_bumps hv (h.mixed_reading k hxy) (half_pos he)
  refine ⟨δ/2,half_pos hδ,eventually_map.mpr ?_⟩
  filter_upwards [hw,hz] with n hn hz' X Y hd hX hY
  rw [Return.list_ofFn]
  refine Return.Recurrence.relative h₁ (hr n) hz'.1 hδ he ?_ hX hY
    (fun _ hη => close_kernel_on h (Cloud.nodup_ofFn_append.mp hd) hη)
  rw [hz'.2]
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
