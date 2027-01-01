module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Measured.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Variable.Resolver

/-! Pass a family of measured bounds to the common weighted
inverse. The only remaining hypotheses describe the actual
matrix on one-column and many-cell inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Tower
open QFTInfra.Foundation (Point)

namespace Measured

variable {I E W E' W' G : Type} [TopologicalSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x v : I} {N n b : ℕ} {γ δ σ k e c C R K H D τ : ℝ}
    {f : Course I E W} {g : Course I E' W'}

open Atlas (Cell Space)
open Projection.Orientation

variable {m : ℕ} {r : Cost k} {μ a : ℝ}
    (g : ∀ l, Sheet (Carrier.State W G) k l)
    (A : ∀ l, (g (l*b)).V →L[ℝ] (g l).V)
    (t : Path b m r.c a τ)

local notation "V" => Carrier.State W G

structure Realized (f : Course I E W) (n : ℕ) (v : I) (γ μ : ℝ) : Prop where
  one : ∀ i : Fin m, let l := t.n i.succ
    ∃ D : Cell l → Cell.Digit b → V →L[ℝ] V,
      (∀ u : Cell l, ∀ j : Cell.Digit b, ∀ x : V,
        A l ((g (l*b)).c.inject ℝ _ {u.child j} ((g (l*b)).u.pack (u.child j) x)) =
          (g l).c.inject ℝ _ {u} ((g l).u.pack u (D u j x))) ∧
      ∀ u j, Carrier.Aligned f.q f.s (f.T n v (offset μ u (u.child j)))
        (D u j) (offset μ u (u.child j)) ((b:ℝ)^(-γ)) r.c r.C
  many : ∀ i : Fin m,
    let l := t.n i.succ
    ∀ s ∈ (g (l*b)).c.live, (∀ x : Cell (l*b), s ≠ {x}) → ∀ y : (g (l*b)).G s,
      Canvas.Column (A l) (around l b 2) (r.D*(b:ℝ)^(-γ)) s y

variable {g A t}

omit [TopologicalSpace I] in
theorem Realized.resolve [CompleteSpace E] {Z : Type} (z : Z → Space)
    (h : Realized g A t f n v γ μ) (hf : Cover f b n v γ r.c r.C r.K e H R)
    (hk : 4*r.C ≤ r.K) (hb : Budget b γ r.c r.κ r.C k r.K μ r.D σ τ a)
    (p : Choice b r.c r.κ) :
    ∃ y : Projected g t r.K E Z, Verifies g A t z y σ e
      (Carrier.coordinate f.q) (Carrier.insert f.s) (Carrier.insert (f.j v)) ∧
      ∀ i l, y.P l i = (g (t.n i)).c.change (g (t.n i)).G (y.r l i) := by
  apply Variable.resolve g A t z p (Carrier.ready G hf.initial) hb
  refine ⟨fun i => ?_,h.many⟩
  exact Carrier.rule (h.one i).choose (h.one i).choose_spec.1 (h.one i).choose_spec.2 le_rfl hk

end Measured

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
