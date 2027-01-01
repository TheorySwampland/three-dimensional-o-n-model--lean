module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Covered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Single

/-! Uniform support counts and separation for all seven
two-region comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact

open Metric Set Real
open Bow.Fan (notch convexChart concaveChart pairChart RimSet)
open Latitude (widths)

variable {θ d r u w l β : ℝ}

namespace Panel

theorem upper_rim (p : Panel θ d u β w l) (b : ℝ) (hr : r ∈ widths) :
    RimSet w (upper (θ,r) d b (b+u)) (upper (θ,r) d (b-u) b)
      ((convexChart θ d b u).disk r) := by
  have h := p.scene.view hr
  obtain ⟨ha,hb⟩ := ends_support θ d r b u
  exact complete_rim (p.outer_basis hr b) (by decide)
    ((h.outer_rim ..).trans hb) ((h.outer_rim ..).trans ha)

theorem lower_rim (p : Panel θ d u β w l) (b : ℝ) (hr : r ∈ widths) :
    RimSet w (lower (θ,r) d b (b+u)) (lower (θ,r) d (b-u) b)
      ((concaveChart θ d b u).disk r) := by
  have h := p.scene.view hr
  obtain ⟨ha,hb⟩ := ends_support θ d r b u
  exact complete_rim (p.inner_basis hr b) (by decide)
    ((h.inner_rim ..).trans hb) ((h.inner_rim ..).trans ha)

theorem joined_rim (p : Panel θ d u β w l) (b : ℝ) (hr : r ∈ widths) :
    RimSet w (join (θ,r) d b (b+u)) (join (θ,r) d (b-u) b)
      ((convexChart θ d b u).disk r) := by
  obtain ⟨ha,hb,hc⟩ := basic (p.scene.view hr) b u
  exact complete_rim (p.outer_basis hr b) (by decide)
    (hb.union hc).shell (ha.union hb).shell

theorem met_rim (p : Panel θ d u β w l) (b : ℝ) (hr : r ∈ widths) :
    RimSet w (cap (θ,r) d b ∩ cap (θ,r) d (b+u))
      (cap (θ,r) d (b-u) ∩ cap (θ,r) d b) ((concaveChart θ d b u).disk r) := by
  obtain ⟨ha,hb,hc⟩ := basic (p.scene.view hr) b u
  exact complete_rim (p.inner_basis hr b) (by decide)
    (hb.inter hc).shell (ha.inter hb).shell

theorem pair_rim (p : Panel θ d u β w l) (hu : u ≤ π/2) (b : ℝ) (hr : r ∈ widths) :
    RimSet w (cap (θ,r) d (b+u)) (cap (θ,r) d (b-u)) ((pairChart θ d b u).disk r) := by
  obtain ⟨ha,_,hc⟩ := basic (p.scene.view hr) b u
  exact complete_rim (p.pair_basis hr b hu) (by decide) hc ha

theorem plus_rim (p : Panel θ d u β w l) (b : ℝ) (k : ℝ → ℝ) (hr : r ∈ widths) :
    RimSet w (cap (θ,r) d b) (join (θ,r) d (b-u) (b+u))
      ((notch θ d b (u/2) k).disk r) := by
  obtain ⟨ha,hb,hc⟩ := basic (p.scene.view hr) b u
  rw [Fan.notch_disk _ _ _ _ _ _ (p.scene.view hr)]
  exact (p.base_set hr b).rim (by decide) hb (ha.union hc) hb

theorem minus_rim (p : Panel θ d u β w l) (b : ℝ) (k : ℝ → ℝ) (hr : r ∈ widths) :
    RimSet w (cap (θ,r) d (b-u) ∩ cap (θ,r) d (b+u)) (cap (θ,r) d b)
      ((notch θ d b (u/2) k).disk r) := by
  obtain ⟨ha,hb,hc⟩ := basic (p.scene.view hr) b u
  rw [Fan.notch_disk _ _ _ _ _ _ (p.scene.view hr)]
  exact (p.base_set hr b).rim (by decide) (ha.inter hc) hb hb

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact
end
