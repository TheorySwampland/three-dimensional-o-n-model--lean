module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Array

/-! The field view of the flattened product computes the
conditional product of all the active letters, including the empty
assignment. -/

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
open Letter.Period.Magnetic.Recovery.Seed (separate_eq)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Letter.Period.Magnetic.Initial (Moments reader_moments)
open Letter.Packet.Sensor (step)
variable {Y : A → Mass F u} {U : Reader A} {Z : Field 2 → ℝ}
    {w : Fin n → Field 2 → Field 2} (hw : ∀ i, View μ Δ (L.scale i) (L.center i) (w i))
    (o : F.Tables) (hv : v < 1/2)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hR : Respects θ o hA hv R) (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r)
local notation "J" => Full.Child m S.r

def read_children (U : Reader A) (w : Fin n → Field 2 → Field 2)
    (x : Fin n → J → A) (ω : Field 2) :=
  ∏ i, ∏ j, (U.law (child Δ m (w i ω) (Full.position m S.r j))).mass (x i j)

theorem read_equal (U : Reader A) (w : Fin n → Field 2 → Field 2)
    (x : Fin n → J → A) (ω : Field 2) :
    (∏ l, (U.law (moved S w l ω)).mass (flatten_word x l)) =
      read_children S U w x ω := by
  rw [← finProdFinEquiv.prod_comp (fun l =>
    (U.law (moved S w l ω)).mass (flatten_word x l)),Fintype.prod_prod_type]
  simp only [moved,flatten_word,Equiv.symm_apply_apply,read_children]

include hμ hw in
theorem read_integrable (hZ : Moments μ Z) (U : Reader A) (x : Fin n → J → A) :
    Integrable (fun ω => read_children S U w x ω * Z ω) μ.toMeasure := by
  have ht := Moments.prod univ
    (X := fun l ω => (U.law (moved S w l ω)).mass (flatten_word x l))
    (fun l => (reader_moments μ U _).view (viewed L S hμ hw l).preserves)
  simp_rw [← read_equal]
  exact ht.square.integrable_mul hZ.square

include hi hR hμ hw in
theorem read_law (hy : Measures θ hA hu R Δ μ Y U Z) (x : Fin n → J → A) :
    R (L.product θ hA hu (fun i => (Full.layout S).product θ hA hu (Y ∘ x i))) =
      ∫ ω, read_children S U w x ω * Z ω ∂μ.toMeasure := by
  rw [flatten_table L (Full.layout S) θ hA hu R o hv hi hR Y x hu,
    Function.comp_def,hy _ _ _ (viewed L S hμ hw) (flatten_word x)]
  simp_rw [read_equal]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
