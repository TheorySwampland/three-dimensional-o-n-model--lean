module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Compare

/-! A half-turn puts the upper buffer into the lower half of the same frame.
Removing the horizontal axis on that side has zero averaged cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move

open MeasureTheory Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump
open Arm.Slot (charge charge_eq)

open Flat (bar room top bottom window_bar window_bottom window_top)
variable {S : Finset Sweep.Site → ℝ} {r w h W : ℝ}

def upper (r : ℝ) := top r r ∩ {z : ℂ | 0 < z.im}

def innerBar (w h : ℝ) := bar w h ∩ {z : ℂ | 0 < z.im}

theorem window_upper (r : ℝ) : Sweep.Window (upper r) :=
  ⟨(window_top ..).measurable.inter
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet,
    (window_top ..).bounded.subset inter_subset_left⟩

theorem window_inner (w h : ℝ) : Sweep.Window (innerBar w h) :=
  ⟨(window_bar ..).measurable.inter
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet,
    (window_bar ..).bounded.subset inter_subset_left⟩

theorem pair_eq (ht : TranslationInvariant S) (r w h : ℝ) :
    G S r w h = gain S (bar w h) (bottom r r) + gain S (innerBar w h) (upper r) := by
  have e : gain S (innerBar w h) (upper r) = gain S (bar w h) (top r r) := by
    refine gain_congr ht rigid_id (window_inner ..) (window_upper ..) (window_bar ..)
      (window_top ..) ?_ ?_
    · filter_upwards [Front.avoid_im 0] with z hz
      exact and_iff_left_of_imp fun h => lt_of_le_of_ne h.2.1 (Ne.symm hz)
    filter_upwards [Front.avoid_im 0] with z hz
    exact and_iff_left_of_imp fun h => lt_of_le_of_ne h.2 (Ne.symm hz)
  have hd : Disjoint (bar w h) (bottom r r) :=
    disjoint_left.mpr fun _ hz hu => hz.2.1.not_gt hu.2
  rw [e,G,Flat.one,Buffer.price,gain_eq,gain_eq,
    show bottom r r \ bar w h = bottom r r by grind]

theorem widen (hs : Submodular S) (he : ExteriorMonotone S)
    (hw : w ≤ W) (hW : W ≤ r) (hh : h ≤ r) :
    G S r w h ≤ G S r W h := by
  have hd (u : ℝ) : Disjoint (bar u h) (bottom r r) :=
    disjoint_left.mpr fun _ hz hu => hz.2.1.not_gt hu.2
  have hu (u : ℝ) : Disjoint (bar u h) (top r r \ bar u h) :=
    disjoint_left.mpr fun _ hz hv => hv.2 hz
  have hc : Disjoint (bottom r r) (top r r \ bar w h) :=
    disjoint_left.mpr fun z hz hv => (show 0 ≤ z.im from hv.1.2).not_gt hz.2
  have hb : bar w h ⊆ bar W h := fun _ hz => ⟨hz.1.trans_le hw,hz.2⟩
  refine Arm.Slot.Step.compare hs he (window_bar ..) (window_bar ..) (window_bottom ..)
    ((window_top ..).sdiff (window_bar ..)) (window_bottom ..)
    ((window_top ..).sdiff (window_bar ..)) (hd w) (hu w) hc (hd W) (hu W) hb ?_
    (Subset.refl _) (fun _ hz => ⟨hz.1,fun h' => hz.2 (hb h')⟩)
  intro z hz
  by_cases hu : z ∈ bar w h
  · exact Or.inl (Or.inl hu)
  refine Or.inr ⟨⟨⟨hz.1.trans_le hW,?_⟩,hz.2.1⟩,hu⟩
  rw [abs_of_nonneg hz.2.1]
  exact hz.2.2.trans_le hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move
end
