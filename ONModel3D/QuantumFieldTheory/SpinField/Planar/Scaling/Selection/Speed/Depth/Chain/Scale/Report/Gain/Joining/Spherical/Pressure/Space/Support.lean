module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Direct

/-! Isolate a single injected input. No other child support can
contribute, irrespective of the order of parent registrations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space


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
    {v : Vacuum g c a ι d N D} {p : Vacuum.Parameters (g := g) N D R C L}

open Fusion
variable [Fintype h.X] {d' : Canvas h.X}
    {G' : Finset h.X → Type}
    [∀ i, NormedAddCommGroup (G' i)] [∀ i, NormedSpace ℂ (G' i)]

namespace Label

variable [∀ i, CompleteSpace (G' i)] (b : Label v p s E P)
    (o : Decoder d' s P G') (ht : Tracks g.G F)
    (hs : Cauchy.price R (2*(2*B)) ≤ C)

variable {i : Finset g.X}

theorem vanish_at {x : V} (he : c.atSet ℂ G i (ι x) = 0) :
    (b.combine o ht hs).single i x = 0 := by
  refine Eq.trans ?_ ((b.combine o ht hs).single i).map_zero
  rw [b.single_eq o ht hs,b.single_eq o ht hs]
  refine sum_congr rfl fun j hj => ?_
  rw [piece,piece,b.direct_eq hj (by rw [map_zero,map_zero,he])]

theorem applied (hi : i ∈ g.S) {x : V}
    (he : ∀ j ∈ g.S, j ≠ i → c.atSet ℂ G j (ι x) = 0) :
    (b.combine o ht hs).derivative 0 x = ∑ j ∈ index r i, b.piece o j x := by
  rw [Layer.Combine.apply_zero _ (b.raw o ht hs),sum_eq_single_of_mem i hi]
  · exact b.single_eq o ht hs i x
  exact fun j hj hji => b.vanish_at o ht hs (he j hj hji)

end Label

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space
end
