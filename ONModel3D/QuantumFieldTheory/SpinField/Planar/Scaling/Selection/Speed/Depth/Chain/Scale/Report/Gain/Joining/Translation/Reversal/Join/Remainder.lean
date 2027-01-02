module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Nodes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Install
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Rest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Carrier

/-! Match the uninstalled part of the list with the actual list of unassigned pins. Only node equality is needed, since the physical price has already been restored. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow MeasureTheory
open Mark.Tree (nodes nodes_join)
open Acceleration.Support (Fiber Carrier Space point)
open Acceleration.Start.Local (region site)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X V Y : Finset Site}
    {a χ : Wide} {l : List ↥V} {i j : ↥V}
    (p : ∀ i : ↥V, Fiber F v r {i.val})
    (hr : 0 < r) (hu : r/2 ≤ u) (hg : u+v < r)
    (hV : V ⊆ X) {x : Fiber F u r X} (hd : Disjoint Y (named l))
    (hy : Y ⊆ X) (hw : Carrier F u r Y x.val)

set_option maxHeartbeats 900000
open Translation.Reversal.Monomial
  (Frozen frozen frozen_value frozenOrder frozen_on frozenPrice unassigned unfilled rest rest_tested
   rest_nodes place_free join join_carrier)

variable {J : Finset ↥V} (hn : l.Nodup) (hl : ∀ i : ↥V, i ∈ l ↔ i ∉ J)
    (hd' : Disjoint (unassigned V J) Y)
    {f : Table.Map (Fiber F u r X)} (hf : Symmetric a (fixed f))
    (T₀ : Table.Map (Frozen F v r (unassigned V J)))
    (hT : ∀ y : Frozen F v r (unassigned V J), ∀ h : Carrier F u r X (Translation.Reversal.Monomial.join x.val y),
      frozenPrice χ y * T₀ y =
        Slot.price F a.val (Translation.Reversal.Monomial.join x.val y) * f ⟨Translation.Reversal.Monomial.join x.val y,h⟩)

include hl in
theorem unassigned_named : named l = unassigned V J := by
  ext i
  by_cases h : i ∈ V
  · let j : ↥V := ⟨i,h⟩
    change j.val ∈ named l ↔ j.val ∈ V \ J.image Subtype.val
    rw [mem_named,hl,mem_sdiff,and_iff_right j.property]
    apply not_congr
    constructor
    · exact fun hj => mem_image.mpr ⟨j,hj,rfl⟩
    intro hji
    obtain ⟨k,hk,he⟩ := mem_image.mp hji
    exact (Subtype.ext he : k = j) ▸ hk
  exact iff_of_false (fun hi => h (named_sub l hi)) (fun hi => h (mem_sdiff.mp hi).1)

include hr hu hg hV hy hw hn hl hd' in
theorem install_complement :
    nodes (install p x l).val = nodes (Translation.Reversal.Monomial.join x.val (frozenOrder (rest J p))) := by
  rw [install_nodes p hr hu hg hV (by rw [unassigned_named hl]; exact hd'.symm) hy hw hn]
  ext j
  simp only [mem_union,mem_biUnion,List.mem_toFinset,hl,rest_nodes]

include hr hu hg hV hy hw hn hl hd' hf hT in
theorem collected_at (ha : a.val ≤ χ.val) :
    Slot.price F a.val x.val * collect a χ (fun i => point χ (p i)) l f x =
      N.eval _ (frozen (unfilled J (fun i => point χ (p i)))) T₀ := by
  have h₁ : Disjoint Y (named l) := by rw [unassigned_named hl]; exact hd'.symm
  have h₂ := join_carrier hr hu hg hd'.symm (union_subset hy (sdiff_subset.trans hV))
    hw (frozenOrder (rest J p))
  rw [paid_install p hr hu hg hV h₁ hy hw ha hn]
  change _ = N.eval _ (frozen (fun i => point χ (rest J p i))) T₀
  rw [frozen_value,hT _ h₂]
  have he := hf 0 _ _ (install p x l).property h₂
    (install_complement p hr hu hg hV hy hw hn hl hd')
  rw [Component.paid,Component.paid,dite_eq_left (install p x l).property,dite_eq_left h₂,
    fixed_apply,fixed_apply] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
