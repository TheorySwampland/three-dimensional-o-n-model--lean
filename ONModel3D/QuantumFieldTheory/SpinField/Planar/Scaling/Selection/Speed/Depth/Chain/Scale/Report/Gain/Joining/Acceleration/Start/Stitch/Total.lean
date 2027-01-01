module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Graph

/-! The total differentiated reading of a mixed graph is the derivative of its original scalar. Its original cut index set decomposes it into root and edge terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset Network Network.Flow Network.Flow.Mark
open Letter.Period.Magnetic.Insertion.Tree (Branch Wall Template)
open Letter.Period.Magnetic.Insertion.Tree.Route (Words Adjacent Tangent Dual)
open Spherical Spherical.Mixed
open UniqueCFT.Rigidity.Arc (Jet)
open Critical (Spacing)
open scoped Classical

variable {κ ι : Type} {n : ℕ} [Fintype κ] (b : Book κ)
    {W : Letter.Period.Magnetic.Insertion.Tree.Route.Test (n+1)} {V H : Letter.Period.Magnetic.Insertion.Tree.Route.Test n}
    {D' : Module.End (Jet ℂ (n+1)) (κ → Jet ℂ (n+1))}
    {D : Module.End (Jet ℂ n) (κ → Jet ℂ n)} {C : Matrix κ κ (Jet ℂ n)}
    {x : Words (n+1)} {v d : Words n} (z u : Atlas.Space)

open Speed.Depth.Radial.Magnetic.Word
open Diagram.Forest (children roots)
open Network.Flow.Room (markSet)

theorem tangent_product {β : Type} {s : Finset β}
    {x : β → Words (n+1)} {y : β → Branch (Words n) ι}
    (h : ∀ i ∈ s, Tangent (x i) (y i).base (y i).total) :
    Tangent (∏ i ∈ s, x i) (∏ i ∈ s, y i).base (∏ i ∈ s, y i).total := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact Tangent.one
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

variable (h : Adjacent W V H) (hd : Dual D' D C) (F : Frame κ)
    {s : Diagram.Shape} (r p : Diagram.Data s) (f : Diagram.Chain s → Atlas.Space)
    (k : Diagram.Chain s → ℕ → Bool) (e : Diagram.Chain s → ℕ → ι)

local notation "evalAt" => Source.value W (token _ ∘ labels b F.ratio r p f z) (Book.key D')
local notation "subtreeAt" => build b D C V H F r p f z k e
include h hd

set_option maxHeartbeats 800000 in
theorem tangent_program :
    let t := program b D C V H F r p f z k e
    Tangent (evalAt ((b.scheme s).program F.protect F.ratio.val p)) t.base t.total := by
  have hv (m : ℕ) (i : Diagram.Branch s) :
      Tangent (evalAt ((b.scheme s).build F.protect F.ratio.val p m i))
        (subtreeAt m i).base (subtreeAt m i).total := by
    induction m generalizing i with
    | zero =>
      simp only [Cut.Scheme.build,Source.word,Multiset.map_zero,Multiset.prod_zero]
      exact Tangent.one
    | succ m ih =>
      cases i with
      | inl i =>
        simp only [Cut.Scheme.build,Cut.Scheme.step,Source.word,Multiset.map_singleton,
          Multiset.prod_singleton]
        exact Tangent.leg (p.1 i)
      | inr i =>
        rw [build,Cut.Scheme.build,Cut.Scheme.step,wall,Source.merge]
        have ht := tangent_product
          (s := children F.protect F.ratio.val p univ (some (.inr i))) (fun j _ => ih j)
        exact tangent_segment b z (f i) h hd ht F.ratio (r.2 i) (k i) (e i) (s.2.2 i+1)
  dsimp only
  rw [Cut.Scheme.program,Cut.Scheme.branch,Source.merge,program]
  exact tangent_product fun i _ => hv _ i

theorem tangent_graph (g : Graph) (Y : Atlas.Space) :
    let t := output b D C V H F g z Y
    Tangent (g.state z b W D' F) t.base t.total := by
  have hb := output_base b D' (0 : Matrix κ κ (Jet ℂ (n+1))) W W F g z Y
  rw [output,program_base] at hb
  rw [← hb]
  exact tangent_program b z h hd F (draw (kinds g.word) g.word.2)
    (draw (kinds g.word) (g.place z).2) (chartOf g) (side F g Y) (number g)

theorem graph_dot (g : Graph) (Y : Atlas.Space) :
    Jet.dot n (g.value z b W D' F) =
      (Template.read V H).root (output b D C V H F g z Y) +
        ∑ i ∈ markSet g.word, (Template.read V H).edge (output b D C V H F g z Y) i := by
  rw [← decompose]
  exact (tangent_graph b z h hd F g Y W V H h).2.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
