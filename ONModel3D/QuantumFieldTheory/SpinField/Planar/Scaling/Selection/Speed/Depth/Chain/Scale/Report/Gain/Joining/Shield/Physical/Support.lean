module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Descent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Target

/-! The generated descendant set is the least closed subtree.
Equal-level injective parent lists therefore meet the separation
requirement of the parent array identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical

variable {m : ℕ} {L : Experiment.Layout m} {i j : L.Index}

theorem below_self (L : Experiment.Layout m) (i : L.Index) : i ∈ below L i :=
  mem_filter.mpr ⟨mem_univ _,Descends.first⟩

theorem mem_below : j ∈ below L i ↔ Layer.Below L i j := by
  constructor
  · intro h
    have hh : Descends L i j := (mem_filter.mp h).2
    clear h
    induction hh with
    | first => exact Layer.Below.self L i
    | step d _ ih => exact ih.trans (Layer.Below.daughter _ d)
  intro h
  exact h _ (below_closed L i) (below_self L i)

theorem below_pairwise {I : Type} (hl : L.Separate) {f : I → L.Index}
    (hf : Function.Injective f) (he : ∀ i j, L.level (f i) = L.level (f j)) :
    Pairwise (fun i j => Disjoint (below L (f i)) (below L (f j))) :=
  fun i j h => below_apart hl (he i j) (fun hh => h (hf hh))

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
