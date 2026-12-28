module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.TopPair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Uniform
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Select
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Cube
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output.Uniform

/-! At every sufficiently large returning radius, the two moving
lattice sites have distinct limits in the closed probe windows.
The positive margin is uniform over both windows on the same tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output

open FirstZero.Orbit (Cycle unitReading eventual_uniform)

open Collision Filter QFTInfra.Foundation
open FirstZero.Orbit.Output (zone_compact)

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {q : Cycle} {k : ℕ}

theorem uniform_at {Γ : Ring.Gauge} (h : SelectedAt ν S z μ Γ q) (hd : Terminal.Degree (unitReading μ) (k+2))
    {s : ℝ} (hs : s ≠ 0) {W : Peak.Windows} {B : ℝ}
    (hw : Peak.StrongAt W Γ (unitReading μ (k+2)) B (k+2)) :
    ∀ᶠ p in limit q, ∀ i ∈ W.first.sites p.2.2, ∀ j ∈ W.second.sites p.2.2,
      Signal.scale k/2 ≤ Signal.pairAt (ν p.2.2) z Γ k s p.1 p.2 i j := by
  rw [limit, eventually_curry_iff]
  filter_upwards [(eventually_ge_atTop (10:ℝ)).filter_mono q.far_le,
    TopPair.lower_at hw h hd (by omega)] with R hr hl
  refine eventual_uniform q.main (S := fun a => W.first.sites a.2) fun i hi =>
    eventual_uniform q.main (S := fun a => W.second.sites a.2) fun j hj => ?_
  obtain ⟨x,hx,hi'⟩ := zone_compact q.main W.first W.pos hi
  obtain ⟨y,hy,hj'⟩ := zone_compact q.main W.second W.pos hj
  have sx := W.slab (x := x) (Or.inl hx)
  have sy := W.slab (x := y) (Or.inr hy)
  have hne := W.ne hx hy
  refine (pair_limit_at h.toSampleAt hr k s sx sy hne hi' hj').eventually_const_le ?_
  rw [marked_eq_at h.toSampleAt hd hs hr sx sy hne]
  exact (half_lt_self (Signal.scale_pos k)).trans_le
    (le_mul_of_one_le_right (Signal.scale_pos k).le (hl x hx y hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output
