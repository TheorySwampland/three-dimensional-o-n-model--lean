module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Transfer

/-! The calibrated probabilities are independent of the scaling dimension used to read the children. Insert the actual dimension of the current physical field. -/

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

open Letter.Packet.Field.Overlap (marginal)
open Letter.Period.Magnetic.Packing (Grid)
open Chart.Child (active private_mass)

def atChild (d : ℝ) (U : Reader A) (w : Fin n → Field 2 → Field 2)
    (x : Fin n → J → A) (ω : Field 2) :=
  ∏ i, ∏ j, (U.law (child d m (w i ω) (Full.position m S.r j))).mass (x i j)

include hc hk in
theorem step_at (d : ℝ) (U : Reader A) (ω : Field 2) (a : A) :
    ((step d K U).law ω).mass a =
      ∑ x : J → A, (∏ j, (U.law (child d m ω (Full.position m S.r j))).mass (x j)) *
        Full.probability K a x := by
  let _ : Nonempty A := ⟨a⟩
  let R := fun i : Grid m => U.law (child d m ω i.val)
  let e : ↥K.cell ↪ Grid m :=
    ⟨Meet.Terminal.cell hc,fun _ _ h => Subtype.ext (congrArg (fun i : Grid m => i.val) h)⟩
  rw [Letter.Packet.Sensor.step,Law.bind_mass]
  refine (marginal R e (fun y => (K.rule y).mass a)).symm.trans ?_
  refine Eq.trans ?_ (marginal R (active m S.r) (Full.probability K a))
  exact sum_congr rfl fun x _ => congrArg (_ * ·) (private_mass S hc hk a x)

include hc hk in
theorem conditional_at (d : ℝ) (U : Reader A) (w : Fin n → Field 2 → Field 2)
    (a : Fin n → A) (ω : Field 2) :
    (∏ i, ((step d K U).law (w i ω)).mass (a i)) =
      ∑ x : Fin n → J → A, (∏ i, Full.probability K (a i) (x i)) * atChild S d U w x ω := by
  simp only [step_at S hc hk,Fintype.prod_sum,prod_mul_distrib,atChild]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
