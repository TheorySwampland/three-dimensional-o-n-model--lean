module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.State

/-! Give a cleared exterior a single linear reader. Every local family can be substituted into this reader using the same spatially varying wall matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

open Flow.Mark.Tree (nodes mem_nodes)
open Reconcile.Dynamic (state rule evaluates)
open Letter.Period.Magnetic.Insertion.Tree (enclose encloses)
open Room (ClearAt LocalAt Proper)

variable [Fintype κ] (b : Book κ) (L : Space J →ₗ[J] J)
    (G : Sphere → Matrix κ κ J)

theorem linear_rule (i : Item) :
    ∃ U : Module.End J (Space J), ∀ x, rule b L G F.ratio i x = U x := by
  rcases i with i|⟨p,r,n⟩
  · exact ⟨LinearMap.mul J _ (Flow.Mark.token J i),fun _ => rfl⟩
  exact ⟨through F b L G (p,r) (n+1),fun x => (through_apply ..).symm⟩

def Socket (O : Flow.Family) (g : Sphere) (R : Space J →ₗ[J] J) : Prop :=
  ∀ {v w : Flow.Family}, (∀ i, LocalAt F.protect F.ratio.val g (v.2 i)) →
    Proper F v → Proper F w → nodes w = nodes O ∪ nodes v →
    L (state b L G F w) = R (state b L G F v)

variable {F} {O : Flow.Family} {g : Sphere}

variable (hf : Fit F) (hc : ClearAt F O g)

def reader : Space J →ₗ[J] J :=
  L.comp (enclosure (line hf hc) hf.one F.ratio_ge
    (rule b L G F.ratio) (linear_rule F b L G)).choose

theorem reader_apply (x : Space J) :
    reader b L G hf hc x =
      L (enclose (rule b L G F.ratio) F.protect F.ratio.val (nodes O) (surrounds F g) x) := by
  exact congrArg L ((enclosure (line hf hc) hf.one F.ratio_ge
    (rule b L G F.ratio) (linear_rule F b L G)).choose_spec x).symm

theorem opened : Socket F b L G O g (reader b L G hf hc) := by
  intro v w hl hv hw he
  have ho := opening hf hc (v := nodes v) (fun i hi => by
    obtain ⟨k,rfl⟩ := mem_nodes.mp hi
    exact hl k)
  have hw' := evaluates b L G hf hw.legal
  rw [he] at hw'
  have hg := ho.graft hf.one F.ratio_ge hw' (evaluates b L G hf hv.legal)
  have eq := hg.unique (encloses _ hf.one F.ratio_ge _ _) hf.one F.ratio_ge
  rw [eq,reader_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
