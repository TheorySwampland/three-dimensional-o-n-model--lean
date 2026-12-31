module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Hit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Lattice

/-! One angular window. The span of the centres, rather than
the full orbital inclination, determines the price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Metric Set Real
open Latitude (widths belt)

structure Scene (θ d u h : ℝ) : Prop where
  base : θ ∈ belt
  turn : d ∈ Ioc 0 (1/1000)
  angle : u ∈ Ioc 0 π
  span : d*u ≤ 4*h
  positive : 0 < h

variable {θ d u h r b : ℝ} {X : ℝ → Set ℂ}

namespace Scene

theorem view (e : Scene θ d u h) (hr : r ∈ widths) : Data θ d r :=
  ⟨e.base,e.turn,hr⟩

theorem front_grows (e : Scene θ d u h) (b t : ℝ) : Growing (front θ d b t) :=
  growing e.base e.turn _ _

theorem back_grows (e : Scene θ d u h) (b t : ℝ) : Growing (back θ d b t) :=
  growing e.base e.turn _ _

theorem outer_guide (e : Scene θ d u h) (b : ℝ) : Guide (convexChart θ d b u) :=
  guide (e.front_grows ..) (e.back_grows ..) b

theorem inner_guide (e : Scene θ d u h) (b : ℝ) : Guide (concaveChart θ d b u) :=
  guide (e.front_grows ..) (e.back_grows ..) b

theorem outer_side (e : Scene θ d u h) (hr : r ∈ widths) (b : ℝ) (x : ℂ) :
    let g := convexChart θ d b u
    x ∈ side (g.center r) (g.start r) (g.finish r) ↔ 0 < across x b :=
  line_side (p := front θ d b 0) (q := back θ d b u) (r := r)
    ((e.view hr).exit_pos ..) ((e.view hr).exit_pos ..) b x

theorem inner_side (e : Scene θ d u h) (hr : r ∈ widths) (b : ℝ) (x : ℂ) :
    let g := concaveChart θ d b u
    x ∈ side (g.center r) (g.start r) (g.finish r) ↔ 0 < across x b :=
  line_side (p := front θ d b u) (q := back θ d b 0) (r := r)
    ((e.view hr).exit_pos ..) ((e.view hr).exit_pos ..) b x

theorem outer (e : Scene θ d u h) {f : (ℝ → Prop) → Prop}
    (hx : Sheet X) (hf : Test (band b u) f)
    (he : ∀ r ∈ widths, ∀ x, x ∈ X r ↔ f (fun v => x ∈ cap (θ,r) d v))
    (hs : ∀ P, f P → ∃ v ∈ band b u, P v)
    (ha : ∀ P : ℝ → Prop, P b ∨ (P (b-u) ∧ P (b+u)) → f P) :
    Drawn θ d h (convexChart θ d b u) X := by
  refine ⟨hx,band b u,f,hf,he,fun r hr => ⟨?_,outer_hits (e.view hr) e.angle hs ha⟩⟩
  intro v hv
  exact close_line (e.view hr) e.positive e.span (abs_zero.trans_le e.angle.1.le)
    (abs_of_pos e.angle.1).le hv

theorem inner (e : Scene θ d u h) {f : (ℝ → Prop) → Prop}
    (hx : Sheet X) (hf : Test (band b u) f)
    (he : ∀ r ∈ widths, ∀ x, x ∈ X r ↔ f (fun v => x ∈ cap (θ,r) d v))
    (hs : ∀ P, f P → extrema b u P)
    (ha : ∀ P : ℝ → Prop, (∀ v ∈ band b u, P v) → f P) :
    Drawn θ d h (concaveChart θ d b u) X := by
  refine ⟨hx,band b u,f,hf,he,fun r hr => ⟨?_,inner_hits (e.view hr) e.angle hs ha⟩⟩
  intro v hv
  exact close_line (e.view hr) e.positive e.span (abs_of_pos e.angle.1).le
    (abs_zero.trans_le e.angle.1.le) hv

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
