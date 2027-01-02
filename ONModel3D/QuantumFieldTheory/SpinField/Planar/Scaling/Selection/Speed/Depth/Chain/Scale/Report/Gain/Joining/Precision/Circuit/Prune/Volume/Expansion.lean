module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Volume.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Volume.Integral

/-! Evaluate each initial polynomial using its placed point monomials.
Changing to the measured field views preserves the exterior density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic

open MeasureTheory Network Network.Flow Finset Critical
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Polynomial Separate Tested product_tested)
open Letter.Period.Magnetic.Initial.Window (View encoded integrate encode_place emit
  stack_plain encoded_stack placed_plain OnPoints block fold fused density)
open Shield.Spectator.Placed (Avoid)
open Precision.Visit (vacant vacant_integral)
open Slot (Mass)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u q v d : ℝ} {D : Set Item}
    {μ : FieldLaw 2} {K : Interaction.Kernel 2} {G : Mobius.Table}
    {Z : Field 2 → ℝ} {θ : Wide} {R : Mass F v →L[ℝ] ℝ}

variable {n : ℕ} {g : Initial.Layout F u q}

theorem Printed.points (h : Printed θ u R D d K G) (hA : 1 ≤ F.protect)
    (hu : u < 1/2) (g : Initial.Layout F u q) {L : Layout F u v n} (hl : Avoid L D) :
    OnPoints g θ d L.scale L.center vacant (fun t => Mobius.Table.value K (t * G))
      (fun Y => R (L.product θ hA hu Y)) := by
  intro x hx
  dsimp only
  let w := fun j => g.graph (x j)
  have hp : Plain (L.assemble w).val :=
    stack_plain _ (fun j => placed_plain g (L.scale j) (L.center j) (hx j))
  rw [L.product_point,h n L hl _ hp,vacant_integral,mul_one]
  have he : encoded d (L.assemble w).val = ∏ j, emit g d (L.scale j) (L.center j) (x j) := by
    have ht := encoded_stack d Frame.unit.2 (L.families w)
    rw [Visit.unit_shrink] at ht
    refine ht.trans (prod_congr rfl fun j _ => ?_)
    have hm : Frame.unit.2 * L.scale j = L.scale j := Subtype.ext (one_mul _)
    have hs : Frame.unit.2.val • L.center j = L.center j := one_smul ℝ _
    have ht' := encode_place g d Frame.unit.2 (L.scale j) (L.center j) (hx j)
    rw [hm,hs] at ht'
    exact ht'
  rw [he]

theorem Folded.products (hf : Folded F u v q D d μ K G Z)
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (hg : Initial.Admissible F θ d)
    (ht : Tested R) (h : Printed θ u R D d K G) :
    products θ hA hu R D μ g hg Z := by
  intro n L hl w hw p
  have hs : Separate (F := F) (u := u) (n := n) (fun x => R (L.product θ hA hu x)) := by
    obtain ⟨t,ht⟩ := ht
    simp only [ht]
    exact fun y j => product_tested L θ hA hu y j t
  refine (Initial.Window.recursive hg hs (h.points hA hu g hl) ?_ p).trans
    ((hf n L hl p).trans ?_)
  · intro r t
    rw [smul_mul_assoc,map_smul,smul_eq_mul,mul_comm]
  exact integral_congr_ae (.of_forall fun ω => congrArg (· * Z ω)
    (prod_congr rfl fun i _ => (hw i).value (p i) ω))

theorem Fused.products (hf : Fused F u v q D d μ K G Z)
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (hg : Initial.Admissible F θ d)
    (ht : Tested R) (h : Printed θ u R D d K G) :
    products θ hA hu R D μ g hg Z :=
  hf.folded.products hA hu hg ht h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic
end
