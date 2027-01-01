module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Fiber

/-! Compute a single-support contribution without a derivative.
The sum ranges over the fiber of its actual registration. -/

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

def piece (j : J) (x : V) := o.π (d'.inject ℂ G' (r.site j)
  (o.Y (r.site j) (o.K j (b.run j (ι x)))))

theorem single_eq (i : Finset g.X) (x : V) :
    (b.combine o ht hs).single i x = ∑ j ∈ index r i, b.piece o j x := by
  rw [Layer.Combine.single_apply (b.raw o ht hs) (b.homogeneity o ht hs)]
  refine Eq.trans (b.reindex o ht hs (fun t => (b.combine o ht hs).product t x) i) ?_
  refine sum_congr rfl fun j _ => ?_
  erw [Layer.Combine.product,prod_singleton,singleton_biUnion]
  rfl

omit [Fintype h.X] [∀ i, CompleteSpace (G' i)] in
theorem direct_eq {x y : V} {j : J} (hj : j ∈ index r i)
    (he : c.atSet ℂ G i (ι x) = c.atSet ℂ G i (ι y)) :
    b.run j (ι x) = b.run j (ι y) := by
  unfold run
  split
  · apply congrArg (b.map j)
    funext k
    obtain ⟨k,hk⟩ := k
    rw [(index_mem.mp hj).2,mem_singleton] at hk
    subst k
    simp only [Vacuum.atom,component,scalar,he]
  rfl

end Label

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space
end
