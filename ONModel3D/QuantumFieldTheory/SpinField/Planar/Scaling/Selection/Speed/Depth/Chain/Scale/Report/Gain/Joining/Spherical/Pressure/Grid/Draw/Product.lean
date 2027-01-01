module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Decode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Transfer

/-! An actual registered product is injected only at the union of its sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Label

open Reference Translation.Vacuum Finset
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
    [Fintype h.X] {d' : Canvas h.X}
    {G' : Finset h.X → Type}
    [∀ i, NormedAddCommGroup (G' i)] [∀ i, NormedSpace ℂ (G' i)]
    [∀ i, CompleteSpace (G' i)] (b : Label v p s E P)
    (m : Word.Menu d' s P G') (ht : Tracks g.G F)
    (hs : Cauchy.price R (2*(2*B)) ≤ C)

theorem decode_product (x : V) (t : Finset J) (f : ∀ j, P j)
    (hf : ∀ j ∈ t, b.run j (ι x) = f j) (z : G' (t.biUnion r.site))
    (hz : m.part t (fun j => f j.val) = z) :
    (b.combine m.decoder ht hs).product t x =
      m.π (d'.inject ℂ G' (t.biUnion r.site) z) := by
  have hw : (∏ j ∈ t, (b.combine m.decoder ht hs).label
      ((b.combine m.decoder ht hs).scalar.ι x) j) = ∏ j ∈ t, m.key j (f j) :=
    prod_congr rfl fun j hj => congrArg (m.key j) (hf j hj)
  exact congrArg (fun y => m.π (d'.inject ℂ G' (t.biUnion r.site) y))
    ((congrArg (m.combine (t.biUnion r.site)) hw).trans ((m.measured t f).trans hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Label
end
