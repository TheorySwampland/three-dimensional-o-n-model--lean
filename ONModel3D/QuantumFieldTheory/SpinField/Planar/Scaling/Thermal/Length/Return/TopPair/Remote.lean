module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.TopPair.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Far.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Close
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Pair

/-! Uniformity of the one-leg remote column on the outward return.
For a single pair both readouts can be tested at the two points
themselves, so no supplementary mesh limit is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.TopPair

open Collision Filter QFTInfra.Foundation
open FirstZero.Orbit (Cycle)
open Pole (tip remote)

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {q : Cycle}

theorem remote_relative (h : SelectedAt ν S z μ Γ q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in q.far, ∀ x : Point 2, ‖x‖ ≤ 2 →
      |Γ.kernel x (remote R) - Γ.radial R| ≤ Γ.radial R * ε := by
  filter_upwards [estimate_far_at h 1 ((1/2:ℝ) • tip) 2 (half_pos hε),
    (eventually_ge_atTop (10:ℝ)).filter_mono q.far_le] with R he hr x hx
  have hp := Γ.positive (by linarith only [hr] : 0 < R)
  have hn := Peak.ne_remote hr hx
  have hi : ([x] ++ [remote R]).Nodup := by simp [hn]
  obtain ⟨δ,hd,hf⟩ := he [x] [remote R] rfl rfl (by simpa) (by simp [remote])
  have hu := hf _ _ hi (Cloud.Close.refl hd _) (Cloud.Close.refl hd _)
  rw [pow_one, h.first, mul_one] at hu
  obtain ⟨δ',hd',hg⟩ := readout_collision_on h.toSnapshot 1 hn _ (mul_pos hp (half_pos hε))
  rw [List.replicate_one, List.replicate_one, ← h.pair hn] at hg
  have hv := hg _ _ hi (Cloud.Close.refl hd' _) (Cloud.Close.refl hd' _)
  rw [abs_le] at hu hv ⊢
  constructor <;> linarith only [hu,hv]

theorem bounded_remote (h : SelectedAt ν S z μ Γ q) :
    ∀ᶠ R in q.far, RemoteBound Γ R := by
  filter_upwards [remote_relative h zero_lt_one] with R he x hx
  have hh := abs_le.mp (he x hx)
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.TopPair
