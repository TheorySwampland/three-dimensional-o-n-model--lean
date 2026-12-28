module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Select
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Allow

/-! Uniform control on a ball transfers to the moving lattice insertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Filter Collision QFTInfra.Foundation
open FirstZero.Return (Tail)
open Cloud (Stage points)
open FirstZero.Orbit (stage eventual_uniform)
open NonGaussian.Harmonic.Spatial (point)
open Collision.Odd (averageSingleAt)
open Pole (Admits)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {U : Tail} {H B R ζ ε L : ℝ} {d : ℕ} {X Y : List (Point 2)}

theorem source_of_ball_at (ha : Admits H B d X Y) (h : SampleAt ν S z μ Γ U)
    (hL : |L| ≤ R) (_hζ : 0 < ζ) (hε : 0 < ε)
    (h0 : ∀ x : Point 2, ‖x‖ ≤ ζ → ∃ w : Ring.Wall,
      w.gap x < 0 ∧ ∀ u ∈ X ++ Y, 0 < w.gap u)
    (he : ∀ x : Point 2, ‖x‖ ≤ ζ → |responseAt U ν z Γ B [x] [] X Y - L| ≤ ε/2) :
    SourceAt U ν z Γ H R ζ ε B d X Y L := by
  have hu : ∀ᶠ a in (stage U : Filter Stage), ∀ i : Site, ‖point a.2 i‖ ≤ ζ →
      |averageSingleAt Ring.Stack.empty (ν a.2) z a.2 Γ B (points X a) (points Y a) i - L| ≤ ε := by
    refine eventual_uniform U (S := fun a => {i : Site | ‖point a.2 i‖ ≤ ζ})
      (H := fun a i => |averageSingleAt Ring.Stack.empty (ν a.2) z a.2 Γ B
        (points X a) (points Y a) i - L| ≤ ε) ?_
    intro p hp
    let x := limUnder (stage U : Filter Stage) (fun a => point a.2 (p a))
    have ht : Tendsto (fun a : Stage => point a.2 (p a)) (stage U : Filter Stage) (𝓝 x) :=
      Cloud.tendsto_limUnder_of_bounded ⟨ζ,hp⟩
    have hx : ‖x‖ ≤ ζ := le_of_tendsto ht.norm hp
    obtain ⟨w, hxw, hw⟩ := h0 x hx
    have hr := tendsto_averageSingle_at h B ht hxw hw ha.disjoint
    filter_upwards [Metric.tendsto_nhds.mp hr _ (half_pos hε)] with a hdist
    rw [Real.dist_eq] at hdist
    exact (abs_sub_le _ (responseAt U ν z Γ B [x] [] X Y) _).trans
      ((add_le_add hdist.le (he x hx)).trans_eq (add_halves _))
  exact ((exterior U ha).and hu).mono fun _ hh => ⟨hh.1,hL,hh.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
