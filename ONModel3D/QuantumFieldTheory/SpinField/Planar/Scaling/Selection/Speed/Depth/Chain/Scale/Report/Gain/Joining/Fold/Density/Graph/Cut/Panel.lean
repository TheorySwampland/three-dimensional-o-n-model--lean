module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Entry

/-! Label a physical template by the chain and mark where it occurs.
The common printed list is transported from the unit sphere. No
invariance of the moment functional is used in this relabelling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut Network Diagram WordJet PowerSeries TrivSqZeroExt
open Critical (Spacing)
open scoped Classical

variable {s : Shape} (i : Chain s) (l : ℕ)

def panel (p : Flow.Pattern) : Multiset (Atom s) :=
  (univ : Finset (Fin p.size)).val.map fun j => .inr (i,l,p.point j,p.color j)

def affix (z : Flow.Mark.Leg) : Atom s := .inr (i,l,z.1,z.2.2)

def affixWord : Multiset Flow.Mark.Leg →+ Multiset (Atom s) where
  toFun := Multiset.map (affix i l)
  map_zero' := Multiset.map_zero _
  map_add' := Multiset.map_add _

def register : Flow.Mark.Space Direction →ₐ[Direction] Space (Atom s) :=
  AddMonoidAlgebra.mapDomainAlgHom Direction Direction (affixWord i l)

theorem register_token (z : Flow.Mark.Leg) :
    register i l (Flow.Mark.token Direction z) = Free.token Direction (affix i l z) := by
  change AddMonoidAlgebra.mapDomain (affixWord i l) (AddMonoidAlgebra.single {z} 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  change AddMonoidAlgebra.single (({z} : Multiset Flow.Mark.Leg).map (affix i l)) 1 = _
  rw [Multiset.map_singleton]
  rfl

theorem register_panel (τ : Spacing) (p : Flow.Pattern) :
    register i l (Flow.Mark.word Direction (p.at τ Flow.Frame.unit)) =
      ((panel i l p).map (Free.token Direction)).prod := by
  rw [Flow.Mark.word,map_prod,panel,Multiset.map_map]
  change (∏ k : Fin p.size, register i l (Flow.Mark.token Direction _)) =
    ∏ k : Fin p.size, Free.token Direction (.inr (i,l,p.point k,p.color k))
  refine prod_congr rfl fun k _ => ?_
  rw [register_token]
  change Free.token Direction (Sum.inr (i,l,(0:QFTInfra.Foundation.Point 2) +
    (1:ℝ) • p.point k,p.color k)) = _
  rw [one_smul,zero_add]

variable {α β ι : Type} [Fintype ι] (u v : Slot α β → Direction)

theorem state_combine (w : ι → ℝ) (P : ι → Program α β) :
    fst (state u v (Program.combine w P)) =
      ∑ j, C (w j) • fst (state u v (P j)) := by
  rw [state,Program.value_combine,fst_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [fst_mul,RingHom.comp_apply,first_embed,Algebra.smul_def]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
