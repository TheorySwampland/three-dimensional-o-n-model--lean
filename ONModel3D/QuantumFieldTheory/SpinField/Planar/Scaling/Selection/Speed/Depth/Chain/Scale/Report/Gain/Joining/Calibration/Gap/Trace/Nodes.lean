module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Nodes

/-! Read each group of sites in the parent coordinates. This description
does not depend on the numbering chosen for the finite set of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan

open Network Network.Flow Finset Function
open Slot (Mass Local point)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Report (tile)
open Initial.Place (act stack_mem)
open Mark.Tree (nodes)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u : ℝ} {m M N n a c : ℕ}
    (Y : Fan F m M N n u) {s : Finset (Fin n)}
    (hs : Span Y.bin M N a c s) (hk : Y.k ∉ s) (ha : a ≤ M)
local notation "W" => Local F u

def block (x : Fin n → W) : W := (Y.layout hs hk ha).assemble (x ∘ Y.index s)

def parent (c : ℕ) : Sphere := (Y.origin c,tile F m c)
def child (a : ℕ) (i : Fin n) : Sphere := (Y.x i,tile F m (Y.level a i))

theorem global_act (a c : ℕ) (i : Fin n) (w : Item) :
    act (Y.parent c) (act (Y.center c i,Y.ratio a c i) w) = act (Y.child a i) w := by
  have hc (x : Point 2) : (tile F m c).val • ((Y.ratio a c i).val • x + Y.center c i)
      + Y.origin c = (tile F m (Y.level a i)).val • x + Y.x i := by
    have h : (tile F m c).val * (Y.ratio a c i).val = (tile F m (Y.level a i)).val :=
      mul_div_cancel₀ _ (tile F m c).property.ne'
    rw [smul_add,smul_smul,h,center,smul_inv_smul₀ (tile F m c).property.ne',
      add_assoc,sub_add_cancel]
  have ht (t : Spacing) : tile F m c * (Y.ratio a c i * t) = tile F m (Y.level a i) * t := by
    apply Subtype.ext
    change (tile F m c).val * ((Y.ratio a c i).val * t.val) = (tile F m (Y.level a i)).val * t.val
    rw [← mul_assoc,show (tile F m c).val * (Y.ratio a c i).val = (tile F m (Y.level a i)).val
      from mul_div_cancel₀ _ (tile F m c).property.ne']
  rcases w with ⟨x,t,j⟩ | ⟨x,t,n⟩
  · exact congrArg Sum.inl (Prod.ext (hc x) (Prod.ext (ht t) rfl))
  exact congrArg Sum.inr (Prod.ext (hc x) (Prod.ext (ht t) rfl))

theorem block_mem (x : Fin n → W) (w : Item) :
    w ∈ (nodes (Y.block hs hk ha x).val).image (act (Y.parent c)) ↔
      ∃ i ∈ insert Y.k s, w ∈ (nodes (x i).val).image (act (Y.child a i)) := by
  have ht (z : Item) : z ∈ nodes (Y.block hs hk ha x).val ↔
      ∃ i ∈ insert Y.k s,
        z ∈ (nodes (x i).val).image (act (Y.center c i,Y.ratio a c i)) := by
    change z ∈ nodes (Placement.stack _) ↔ _
    rw [stack_mem]
    have hh (i : Fin n) (w : Family) : nodes (Placement.place (Y.center c i) (Y.ratio a c i) w) =
        (nodes w).image (act (Y.center c i,Y.ratio a c i)) := Place.nodes (Y.center c i,Y.ratio a c i) w
    simp only [Placement.Layout.families,layout,comp_apply,hh]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨Y.index s j,Y.index_mem s j,hj⟩
    rintro ⟨i,hi,h⟩
    refine ⟨(insert Y.k s).equivFin ⟨i,hi⟩,?_⟩
    simpa only [index,Equiv.symm_apply_apply] using h
  rw [mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨i,hi,t,ht,rfl⟩ := (show ∃ i ∈ insert Y.k s, ∃ t ∈ nodes (x i).val,
      act (Y.center c i,Y.ratio a c i) t = z by simpa only [mem_image] using (ht z).mp hz)
    exact ⟨i,hi,mem_image.mpr ⟨t,ht,(Y.global_act a c i t).symm⟩⟩
  rintro ⟨i,hi,h⟩
  obtain ⟨t,ht',rfl⟩ := mem_image.mp h
  exact ⟨_,(ht _).mpr ⟨i,hi,mem_image_of_mem _ ht'⟩,Y.global_act a c i t⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan
end
