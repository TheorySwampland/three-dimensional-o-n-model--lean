module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Cylinder

/-! The spectator enters as a fixed factor of the point table. An absolutely
integrable joint moment gives the iterated magnetic reading. -/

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

theorem vacant_product {n : ℕ} (a : Fin n → Stress.Multiple.Expansion.Window.Block)
    (ω : Field 2) : (Initial.Window.fused Visit.vacant a).value ω = ∏ i, (a i).value ω := by
  rw [Initial.Window.fused_value,Visit.vacant_value,mul_one]

def Fused (F : Frame κ) (u v q : ℝ) (D : Set Item) (d : ℝ) (μ : FieldLaw 2)
    (K : Interaction.Kernel 2) (G : Mobius.Table) (Z : Field 2 → ℝ) : Prop :=
  ∀ n (L : Layout F u v n), Avoid L D → ∀ p : Fin n → Polynomial q,
    let a := fun i => (Initial.Window.block (p i)).place d (L.scale i) (L.center i)
    let H := fun t => Mobius.Table.value K (t * G)
    Integrable (Initial.Window.density (Initial.Window.fused Visit.vacant a) H) ∧
    Initial.Window.integrate (Initial.Window.fused Visit.vacant a) H = ∫ ω, (∏ i, (a i).value ω) * Z ω ∂μ.toMeasure

def Folded (F : Frame κ) (u v q : ℝ) (D : Set Item) (d : ℝ) (μ : FieldLaw 2)
    (K : Interaction.Kernel 2) (G : Mobius.Table) (Z : Field 2 → ℝ) : Prop :=
  ∀ n (L : Layout F u v n), Avoid L D → ∀ p : Fin n → Polynomial q,
    let a := fun i => (Initial.Window.block (p i)).place d (L.scale i) (L.center i)
    Initial.Window.fold Visit.vacant a (fun t => Mobius.Table.value K (t * G)) =
      ∫ ω, (∏ i, (a i).value ω) * Z ω ∂μ.toMeasure

theorem Fused.folded (h : Fused F u v q D d μ K G Z) : Folded F u v q D d μ K G Z := by
  intro n L hl p
  obtain ⟨hi,he⟩ := h n L hl p
  exact (Initial.Window.fold_eq _ _ _ hi).trans he

def Printed (θ : Wide) (u : ℝ) (R : Mass F v →L[ℝ] ℝ)
    (D : Set Item) (d : ℝ) (K : Interaction.Kernel 2) (G : Mobius.Table) : Prop :=
  ∀ n (L : Layout F u v n), Avoid L D → ∀ x : Fin n → Slot.Local F u,
    Plain (L.assemble x).val → R (Slot.point θ (L.assemble x)) =
      Mobius.Table.value K (encoded d (L.assemble x).val * G)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic
end
