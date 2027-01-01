module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Decoder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Atom

/-! Form the real transfer from the graph labels and supportwise
operations. Its analytic bound and the underlying raw labels agree. -/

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

def combine (b : Label v p s E P) (o : Decoder d' s P G') (ht : Tracks g.G F)
    (hs : Cauchy.price R (2*(2*B)) ≤ C) : Layer.Combine g h R C L where
  scalar := v.field p
  F := ↥(d'.space ℂ G')
  π := o.π
  contract := o.contract
  proximity := F
  tracks := ht
  J := J
  r := r
  P := P
  p := b.run
  K := o.K
  Y := d'.decode ℂ G' o.Y
  site := o.site
  analytic _ hz j _ := b.analytic hz j
  B := B
  sizing := s
  priced := o.priced
  initial := b.initial
  smooth := hs

def raw : (b.combine o ht hs).Raw where
  E := E
  v i x := b.Y i (c.atSet ℂ G i x)
  unit := b.unit
  zero i _ := by
    change b.Y i (c.atSet ℂ G i 0) = 0
    rw [map_zero,map_zero]
  analytic i _ := ((b.Y i).comp (c.atSet ℂ G i)).analyticAt _
  register j _ ha := by
    refine ⟨b.map j,fun x => ?_⟩
    exact ite_eq_left ha
  reject j _ ha _ := ite_eq_right ha

end Label

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space
end
