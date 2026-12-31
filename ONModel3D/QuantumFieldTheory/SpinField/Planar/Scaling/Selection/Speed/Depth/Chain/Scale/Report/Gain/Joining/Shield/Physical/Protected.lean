module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Shadows

/-! Identify the occupied set before each cut. Prices whose inputs
are there stay in the numerator. In the upper case all prices can
be kept. In the lower case use the same shadow sets for the batch
and the smaller single-box cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical

variable {T : Type} {m k : ℕ} {L : Experiment.Layout m} {Z : Finset Site} {J : Finset T}

structure Protected (F : Slice L J) (k : ℕ) (D : Finset ↥Z) where
  earlier : Finset L.Index
  cut : Partition F.bottom earlier F.after
  covers : ∀ z ∉ D, Covers earlier k z.val

namespace Slice

variable (F : Slice L J) (G : Shadows L k Z)

def all_kept (Z : Finset Site) (h : ∀ i ∈ J, k+1 ≤ F.cut i) :
    Protected F k (∅ : Finset ↥Z) where
  earlier := F.before ∪ earlier L k
  cut := F.high h
  covers z _ d hz := mem_union_right _ (earlier_covers L k z.val d hz)

def rest : Protected F k (F.removed G) where
  earlier := F.before ∪ F.kept G
  cut := F.low G
  covers _ h d hz := mem_union_right _ (F.kept_covers G h d hz)

end Slice

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
