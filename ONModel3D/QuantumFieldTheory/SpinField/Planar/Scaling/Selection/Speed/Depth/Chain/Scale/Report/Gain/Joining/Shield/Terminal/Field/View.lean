module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Field.Step

/-! Use the actual dimension in every child view of the same integer layout, including when the exponent differs from the base point. -/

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
variable {m : ℕ} {A Θ : Type} [Fintype A] [Fintype Θ] {Δ σ d : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Channel (width m) A} {μ : FieldLaw 2}
    (hμ : Stress.ConformalLaw μ d)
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
    {w : Fin n → Field 2 → Field 2} (hw : ∀ i, View μ d (L.scale i) (L.center i) (w i))
    (o : F.Tables) (hv : v < 1/2)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hR : Respects θ o hA hv R) (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r)
local notation "J" => Full.Child m S.r

def childView (d : ℝ) (w : Fin n → Field 2 → Field 2)
    (l : Fin (n*(Letter.Period.Magnetic.Report.zone m S.r).card)) (ω : Field 2) :=
  child d m (w (finProdFinEquiv.symm l).1 ω)
    (Full.position m S.r (finProdFinEquiv.symm l).2)

include hμ hw in
theorem child_view (l) :
    View μ d ((together L (Full.layout S)).scale l)
      ((together L (Full.layout S)).center l) (childView S d w l) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective l
  unfold childView
  simp only [together,position,size,Equiv.symm_apply_apply,active_center,active_scale]
  exact Visit.cell hμ (hw i) (Chart.Child.active m S.r j)

theorem flattened (d : ℝ) (U : Reader A) (w : Fin n → Field 2 → Field 2)
    (x : Fin n → J → A) (ω : Field 2) :
    (∏ l, (U.law (childView S d w l ω)).mass (flatten_word x l)) = atChild S d U w x ω := by
  rw [← finProdFinEquiv.prod_comp (fun l =>
    (U.law (childView S d w l ω)).mass (flatten_word x l)),Fintype.prod_prod_type]
  simp only [childView,flatten_word,Equiv.symm_apply_apply,atChild]

include hi hR hμ hw in
theorem child_integral (hy : Measures θ hA hu R d μ Y U Z) (x : Fin n → J → A) :
    R (L.product θ hA hu (fun i => (Full.layout S).product θ hA hu (Y ∘ x i))) =
      ∫ ω, atChild S d U w x ω * Z ω ∂μ.toMeasure := by
  rw [flatten_table L (Full.layout S) θ hA hu R o hv hi hR Y x hu,
    Function.comp_def,hy _ _ _ (child_view L S hμ hw) (flatten_word x)]
  simp_rw [flattened]

include hμ hw in
theorem child_integrable (hZ : Moments μ Z) (U : Reader A) (x : Fin n → J → A) :
    Integrable (fun ω => atChild S d U w x ω * Z ω) μ.toMeasure := by
  simp_rw [← flattened]
  exact (Moments.prod univ (X := fun l ω =>
    (U.law (childView S d w l ω)).mass (flatten_word x l))
      (fun l => (reader_moments μ U _).view (child_view L S hμ hw l).preserves)).square.integrable_mul
    hZ.square

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
