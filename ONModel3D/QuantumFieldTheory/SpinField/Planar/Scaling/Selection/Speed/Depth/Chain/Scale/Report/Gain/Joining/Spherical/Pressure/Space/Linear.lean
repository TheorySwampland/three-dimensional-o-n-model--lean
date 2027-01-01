module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Contribution

/-! Homogeneity on the retained atoms follows from the linear
coordinate reading. This reduces the true derivative to singleton
registration values. -/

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

theorem homogeneity (i : Finset g.X) (_ : i ∈ g.S) (x : ↥(c.space ℂ G)) (u : ℂ) :
    (b.raw o ht hs).atom (.inl i) (u • x) = u • (b.raw o ht hs).atom (.inl i) x :=
  map_smul ((Space.center b.Y a b.unit i).comp (c.atSet ℂ G i)) u x

theorem derivative (x : V) :
    (b.combine o ht hs).derivative 0 x =
      ∑ i ∈ g.S, ∑ t ∈ (b.combine o ht hs).factors with (b.combine o ht hs).Single t i,
        (b.combine o ht hs).product t x :=
  Layer.Combine.derivative_apply (b.raw o ht hs) (b.homogeneity o ht hs) x

end Label

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space
end
