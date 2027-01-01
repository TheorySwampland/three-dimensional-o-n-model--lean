module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Atom

/-! Passing to a registered label preserves dependence on the
union of its original child supports. -/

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

open Geometry
open Projection (height)
open Space (Label)
variable {f : g.X → ℝ} {u w : ↥(c.space ℂ G)} {z : ℝ}


theorem label_eq (b : Label v p s E P)
    (he : ∀ i ∈ c.live, z ≤ height f i → c.atSet ℂ G i u = c.atSet ℂ G i w)
    {j : J} (hj : j ∈ r.domain)
    (hh : ∀ x ∈ unionChild (r.label j), z ≤ f x) :
    b.run j u = b.run j w := by
  have hv := mem_powerset.mp (mem_filter.mp (r.inside j hj)).1
  unfold Space.Label.run
  split
  · apply congrArg (b.map j)
    funext i
    exact atom_eq b he (hv i.property) fun x hx =>
      hh x (mem_biUnion.mpr ⟨i.val,i.property,hx⟩)
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
