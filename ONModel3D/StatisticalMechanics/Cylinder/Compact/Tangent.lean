module

public import ONModel3D.StatisticalMechanics.Cylinder.Compact.Scale

/-! At the north pole the longitudinal derivative of the ordered
rotation vanishes. Its transverse differential is the identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compact

open Filter
open Direction (column north)
open Restriction (H)
open scoped Topology

variable {N : ℕ+} {r : ℕ} {β ρ : ℝ}

variable {α : Type*} {l : Filter α} {L : α → ℕ+} {a : α → Rotor.Field N}
  {x : Rotor.Field N} {h : α → H N} {g : H N}

theorem longitudinal {s : List (Rotor.Axis N)} (hs : s.Nodup) :
    HasFDerivAt (𝕜 := ℝ) (Chart.frame s 0) 0 (0 : Rotor.Field N) := by
  induction s with
  | nil => exact hasFDerivAt_const _ _
  | cons j s ih =>
    obtain ⟨hj, hs⟩ := List.nodup_cons.mp hs
    have he (a : Rotor.Field N) : Chart.frame (j :: s) 0 a =
        Real.cos (a j) * Chart.frame s 0 a := by
      rw [Chart.frame_cons, Casimir.plane_first j.property.ne, Chart.frame_absent s hj,
        mul_zero, sub_zero]
    rw [funext he]
    have hc := (hasFDerivAt_apply (𝕜 := ℝ) j (0 : Rotor.Field N)).cos
    simpa [Pi.mul_def] using hc.mul (ih hs)

theorem axis_limit (hL : Tendsto L l Shape.widths) (ha : Tendsto a l (𝓝 x)) (i : Fin N) :
    Tendsto (fun n => Real.sqrt (L n).val •
      ((Chart.point (L n) (a n)).val i - (north N).val i))
      l (𝓝 (Chart.pack (x, 0) i)) := by
  have he (n) : (Chart.point (L n) (a n)).val i =
      Chart.frame (Rotor.order N) i (Chart.scale (L n) (a n)) := by
    rw [← Chart.frame_apply, Chart.point_scale]
  simp only [he, Direction.north_apply, ← Chart.frame_zero (Rotor.order N) i]
  rcases (Fin.zero_le i).eq_or_lt with hi | hi
  · subst i
    rw [Chart.pack_zero]
    exact first_order (longitudinal (Rotor.order_nodup N)) hL ha
  let j : Rotor.Axis N := ⟨i, hi⟩
  rw [Chart.pack_axis x 0 j]
  exact first_order (Chart.frame_deriv (Rotor.order_nodup N) j (Rotor.order_mem j)) hL ha

theorem tangent (hL : Tendsto L l Shape.widths) (ha : Tendsto a l (𝓝 x)) (h : α → H N) :
    Tendsto (fun n => Real.sqrt (L n).val •
      ((column (Rotor.turn (L n) (a n) * (h n).val)).val - (north N).val))
      l (𝓝 (Chart.pack (x, 0))) := by
  simp only [column_eq]
  have he : Tendsto (fun n => fun i => Real.sqrt (L n).val •
      ((Chart.point (L n) (a n)).val i - (north N).val i)) l
      (𝓝 (fun i => Chart.pack (x, 0) i)) :=
    tendsto_pi_nhds.mpr (axis_limit hL ha)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).tendsto _).comp he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compact
end
