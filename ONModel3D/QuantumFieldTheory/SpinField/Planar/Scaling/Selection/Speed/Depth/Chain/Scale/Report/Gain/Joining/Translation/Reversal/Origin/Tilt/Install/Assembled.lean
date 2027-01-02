module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Install.Test

/-! Identifying the moved and passive slots changes only the corresponding site of the full multilinear section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Install

open Finset Network Network.Flow Acceleration
open Scaling.Selection.Letter.Period.Magnetic
open Initial (Tested)
open Support (Space Fiber point)
open Start (includeCell)
open Mark.Tree (nodes)
open Precision.Circuit
open Shield.Frontier.Letter.Activation.Route.Trace
open Function (update_self update_of_ne)
open scoped Classical

variable {κ : Type} {G : Frame κ} {u u₀ v r : ℝ} {X V Y : Finset Site}
    {θ χ : Wide} (hr : 0 < r) (h₀ : r/2 ≤ u) (hu : u ≤ u₀)
    (hv : v ≤ r/2) (hA : 1 ≤ G.protect) (hs : r/2 < 1/2)
    (hV : V ⊆ X) (hY : Y ⊆ X) (hd : Disjoint Y V)
    (hg : u + v < r) (hχ : θ.val ≤ χ.val)
    (S : Table.Map (Fiber G u r X)) (T : Table.Map (Fiber G u₀ r X))
    (U : ↥V → Space G v r {0}) (q : ↥Y → Space G (r/2) r {0})
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
theorem update_active (i : ↥V) (z : Space G v r {0}) :
    (fun j : ↥X => spread hv χ (Function.update U i z) q j.val) =
      Function.update (fun j : ↥X => spread hv χ U q j.val) ⟨i.val,hV i.property⟩
        (includeCell G r hv (Subset.refl {0}) z) := by
  funext j
  by_cases h : j.val = i.val
  · have e : j = ⟨i.val,hV i.property⟩ := Subtype.ext h
    subst j
    rw [update_self,spread,dite_eq_left i.property,update_self]
  rw [update_of_ne (fun he => h (congrArg Subtype.val he)),spread,spread]
  split
  · rw [update_of_ne (fun he => h (congrArg Subtype.val he))]
  rfl

include hd in
theorem update_passive (i : ↥Y) (z : Space G (r/2) r {0}) :
    (fun j : ↥X => spread hv χ U (Function.update q i z) j.val) =
      Function.update (fun j : ↥X => spread hv χ U q j.val) ⟨i.val,hY i.property⟩ z := by
  funext j
  by_cases h : j.val = i.val
  · have e : j = ⟨i.val,hY i.property⟩ := Subtype.ext h
    subst j
    rw [update_self,spread,dite_eq_right (disjoint_left.mp hd i.property),pad,
      dite_eq_left i.property,update_self]
  rw [update_of_ne (fun he => h (congrArg Subtype.val he)),spread,spread]
  split
  · rfl
  rw [pad,pad]
  split
  · rw [update_of_ne (fun he => h (congrArg Subtype.val he))]
  rfl

include hV in
theorem assembled_active :
    Exterior.Separate (P := fun _ : ↥V => {0})
      (fun z => assembled hr h₀ hu hv hA hs T z q χ) := by
  intro y i
  simp only [assembled,update_active hv hV]
  exact reindex_tested _ _ (section_tested hr (h₀.trans hu) hA hs T
    (fun j => spread hv χ y q j.val) ⟨i.val,hV i.property⟩)

include hY hd in
theorem assembled_passive :
    Exterior.Separate (P := fun _ : ↥Y => {0})
      (fun z => assembled hr h₀ hu hv hA hs T U z χ) := by
  intro y i
  simp only [assembled,update_passive hv hY hd]
  exact section_tested hr (h₀.trans hu) hA hs T _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Install
end
