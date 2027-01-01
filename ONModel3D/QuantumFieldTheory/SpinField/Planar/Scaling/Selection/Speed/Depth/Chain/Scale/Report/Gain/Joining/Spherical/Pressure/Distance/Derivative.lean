module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Compress
import Mathlib.Tactic.Positivity

/-! An actual layer has a common weighted derivative modulus for every permitted spatial center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Translation.Vacuum Finset
open Real (exp)
open Projection (Canvas)
open scoped Classical

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Layer V} [Fintype g.X] {c : Canvas g.X}
    {G : Finset g.X → Type}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    {d : Finset g.X → ℕ} {D R C L : ℝ} {N : g.X → Finset g.X}
    {a : ∀ s, G s →L[ℂ] ℂ}
    {ι : V →L[ℝ] ↥(c.space ℂ G)}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : Layer W}
    {J : Type} {F : Gas g.Item}
    {r : Fusion.Registration (blocks F) (Translation.Vacuum.next F g.G g.S) h.H h.S J}
    {B : ℝ} {s : r.Sizing id d (D*(5*R)) B}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : J → Type} [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)]
    {v : Space.Vacuum g c a ι d N D} {p : Space.Vacuum.Parameters (g := g) N D R C L}

open Fusion
variable [Fintype h.X] {d' : Canvas h.X}
    {G' : Finset h.X → Type}
    [∀ i, NormedAddCommGroup (G' i)] [∀ i, NormedSpace ℂ (G' i)]

open Space (Label Decoder)
open Projection (height)

variable [∀ i, CompleteSpace (G' i)] (b : Label v p s E P)
    (o : Decoder d' s P G') (ht : Tracks g.G F)
    (hs : Cauchy.price R (2*(2*B)) ≤ C)

variable {src : g.X → ℝ} {tgt : h.X → ℝ} (hr : Reach r src tgt s.l)

variable {U : V ≃L[ℝ] V} {T : W ≃L[ℝ] W}

include hr in
theorem derivative (hp : Spare (b.combine o ht hs))
    (hi : Input ι U src) (ho : Output o.π T tgt)
    {x : V} (hx : ‖x‖ ≤ R) (y : V) :
    ‖T (((b.combine o ht hs).derivative x - (b.combine o ht hs).derivative 0) y)‖ ≤
      price R (2*(2*B)) * ‖x‖ * ‖U y‖ := by
  have hB := s.lower
  have H := (expansion b o ht hs hr hp).bound_real hi ho v.contract
    (b.combine o ht hs).scalar.radius (by positivity) hx y
  change ‖T ((Cauchy.compress ι o.π (fderiv ℂ (b.combine o ht hs).packet (ι x)) -
    Cauchy.compress ι o.π (fderiv ℂ (b.combine o ht hs).packet (ι 0))) y)‖ ≤ _
  rw [map_zero]
  exact H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
