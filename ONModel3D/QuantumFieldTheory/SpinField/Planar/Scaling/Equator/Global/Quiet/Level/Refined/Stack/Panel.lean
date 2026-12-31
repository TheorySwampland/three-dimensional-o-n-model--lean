module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Charge

/-! Geometric conditions for charging a single step to a shared receiver. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open Strong.Opening (chain flip)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H}
    {M : Set ℂ → VonNeumannAlgebra H} {D E P Q W U B Z : Set ℂ}

/-- Outside a seam the two changes fit between consecutive layers.
An enlargement of the condition to U is charged separately. -/
structure Panel (Z P Q U B D E W : Set ℂ) : Prop where
  change : IsOpen Q
  upper : IsOpen U
  probe : IsOpen B
  next_layer : IsOpen E
  common : IsOpen W
  change_bound : Bornology.IsBounded Q
  upper_bound : Bornology.IsBounded U
  probe_bound : Bornology.IsBounded B
  next_bound : Bornology.IsBounded E
  common_bound : Bornology.IsBounded W
  next : D ⊆ E
  step : P ⊆ U
  separate : Disjoint E W
  left : Disjoint U B
  right : Disjoint W B
  start : D ⊆ U
  stop : B ⊆ E
  below : U \ Z ⊆ E ∪ W
  above : Q \ Z ⊆ U ∪ W
  rim : frontier U ⊆ Z

theorem Panel.cost (d : Panel Z P Q U B D E W) (v : Vacuum x) (w : Seamless M)
    (hs : Cell.Seam M Z) :
    chargeAt x (M P) (M Q) (M B) ≤ chargeAt x (M P) (M U) (M B) + chargeAt x (M D) (M E) (M W) := by
  let A := W \ closure U
  let T := U ∩ W
  have ht : IsOpen T := d.upper.inter d.common
  have ha : IsOpen A := d.common.sdiff isClosed_closure
  have hb : Bornology.IsBounded T := d.common_bound.subset inter_subset_right
  have hc : Bornology.IsBounded A := d.common_bound.subset sdiff_subset
  have hu : Disjoint U A := disjoint_left.mpr fun _ hz h => h.2 (subset_closure hz)
  refine buffer v (w.planar.matrix T ht hb) (w.planar.matrix A ha hc)
    (w.planar.matrix _ d.probe d.probe_bound) (w.planar.isotone d.next)
    (w.planar.locality d.separate) (w.planar.isotone d.step)
    (w.planar.locality hu) (w.planar.locality d.left)
    (w.planar.locality (d.right.mono_left sdiff_subset))
    (w.planar.isotone inter_subset_right) (w.planar.isotone sdiff_subset)
    (join_le.mpr ⟨w.planar.isotone d.start,w.planar.isotone inter_subset_left⟩) ?_ ?_
  · refine join_le.mpr ⟨?_,(w.planar.isotone d.stop).trans (le_join_left ..)⟩
    refine (hs.remove d.upper d.upper_bound).le.trans ((w.planar.isotone ?_).trans
      (w.union_le d.next_layer ht d.next_bound hb))
    intro z hz
    exact (d.below hz).imp id fun hw => ⟨hz.1,hw⟩
  refine (hs.remove d.change d.change_bound).le.trans ((w.planar.isotone ?_).trans
    (w.union_le d.upper ha d.upper_bound hc))
  intro z hz
  by_cases h : z ∈ U
  · exact .inl h
  exact .inr ⟨(d.above hz).resolve_left h,fun h' =>
    hz.2 (d.rim ⟨h',fun hi => h (interior_subset hi)⟩)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
