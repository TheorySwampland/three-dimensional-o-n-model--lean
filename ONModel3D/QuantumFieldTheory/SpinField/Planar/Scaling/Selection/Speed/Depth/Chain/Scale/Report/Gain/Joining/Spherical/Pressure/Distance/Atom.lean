module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Output

/-! An atom depends only on nonempty supports inside its region.
The same statement holds for singleton retained graphs and for
connected marked corrections. -/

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


theorem atom_eq (b : Label v p s E P)
    (he : ∀ i ∈ c.live, z ≤ height f i → c.atSet ℂ G i u = c.atSet ℂ G i w)
    {i : g.Item} (hi : i ∈ atoms g.G g.S)
    (hh : ∀ x ∈ regionOf i, z ≤ f x) :
    v.atom p b.Y b.unit i u = v.atom p b.Y b.unit i w := by
  have hx (j : Finset g.X) (hj : j ∈ g.S) (ht : j ⊆ regionOf i) :
      c.atSet ℂ G j u = c.atSet ℂ G j w := by
    have hv : j ∈ c.live := v.live.symm ▸ hj
    have ha := c.active j hv
    obtain ⟨x,hx⟩ := ha
    refine he j hv ?_
    rw [height,dite_eq_left (c.active j hv)]
    exact (hh x (ht hx)).trans (le_sup' f hx)
  rcases i with i|t
  · have hi' := hx i (inl_mem_disjSum.mp hi) (Subset.refl _)
    simp only [Space.Vacuum.atom,Fusion.component,Space.scalar,hi']
  have hs := mem_powerset.mp (mem_filter.mp (inr_mem_disjSum.mp hi)).1
  simp only [Space.Vacuum.atom,Fusion.component]
  refine congrArg (fun z : ℂ => z • b.unit) (correction_eq _ _ ?_)
  intro j hj
  exact congrArg (a j) (hx j (hs hj) (subset_biUnion_of_mem id hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
