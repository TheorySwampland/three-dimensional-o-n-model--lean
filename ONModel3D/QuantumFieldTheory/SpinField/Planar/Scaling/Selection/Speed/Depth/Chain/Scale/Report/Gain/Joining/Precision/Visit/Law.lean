module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Emission

/-! Use one family of affine views for all the initial letters
and a fixed exterior factor on the same underlying field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose)
open Network.Flow.Slot (Mass Local)
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ}
    (L : Layout F u v n) (H : Layout F q u k)
open MeasureTheory Critical Reference
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Recovery
open Letter.Packet.Field (child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Stress.Multiple.Expansion.Window (placeTest_comp)
variable {m : ℕ} {A Θ : Type} [Fintype A] [Fintype Θ] {Δ σ : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Channel (width m) A} {μ : FieldLaw 2}
    (hμ : Stress.ConformalLaw μ Δ)
open Letter.Period.Magnetic.Initial (Admissible Represents product_tested)
open Letter.Period.Magnetic.Initial.Window (OnPoints encoded integrate encode_place emit
  stack_plain encoded_stack placed_plain)
open Stress.Multiple.Expansion.Window (Block)
variable (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (R : Mass F v →L[ℝ] ℝ)
    {E : Interaction.Kernel 2} {b : Block}
    {g : Letter.Period.Magnetic.Initial.Layout F u q}

def Measures (Δ : ℝ) (μ : FieldLaw 2) (Y : A → Mass F u)
    (U : Reader A) (Z : Field 2 → ℝ) :=
  ∀ n : ℕ, ∀ L : Layout F u v n, ∀ w : Fin n → Field 2 → Field 2,
    (∀ i, View μ Δ (L.scale i) (L.center i) (w i)) → ∀ a : Fin n → A,
      R (L.product θ hA hu (fun i => Y (a i))) =
        ∫ ω, (∏ i, (U.law (w i ω)).mass (a i)) * Z ω ∂μ.toMeasure

theorem measured {Y : A → Mass F u} {U : Reader A}
    (hw : Letter.Period.Magnetic.Initial.Admissible F θ Δ) (hr : Represents g θ Δ Y U)
    (hm : FirstZero.RegularLaw μ) (hs : Mobius.Table.Symmetric E)
    (hp : RepresentsCompactMoments μ E) (hb : b.compact)
    (ht : Tested R) (he : Emits θ R Δ E b) :
    Measures θ hA hu R Δ μ Y U b.value := by
  intro n L w hw' a
  have hf : Separate (F := F) (u := u) (n := n)
      (fun x => R (L.product θ hA hu x)) := by
    obtain ⟨t,ht⟩ := ht
    simp only [ht]
    exact fun y j => product_tested L θ hA hu y j t
  exact Letter.Period.Magnetic.Initial.Window.magnetic hw hr hm hs hp hb hf
    (on_grid L θ hA hu R g he) hw' a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
