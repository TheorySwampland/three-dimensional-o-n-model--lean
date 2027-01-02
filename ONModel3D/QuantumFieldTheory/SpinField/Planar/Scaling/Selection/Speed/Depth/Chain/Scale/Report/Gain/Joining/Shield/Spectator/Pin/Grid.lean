module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Inside

/-! Print the actual mixed moment rule after removing the single common compression. The allowed layouts all stay outside the same old graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin

open Network Network.Flow Finset
open Precision
open Letter.Period.Magnetic (N)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose)
open Network.Flow.Slot (Mass Local)
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ} {D : Set Item}
    (L : Layout F u v n) (H₀ : Layout F q u k)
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

open Placed (Avoid Keeps Observes)
open Recovery.Letter.Restart (wide)
open Letter.Packet.Sensor (D preserving)
open Precision.Visit (vacant vacant_integral)
variable {s : ℝ} {O : Set (Point 2)} {V : Finset Site}
    {H : Mobius.Table → ℝ} {N : ℕ}

def Prints (D : Set Item) (Δ : ℝ) (N : ℕ) (H : Mobius.Table → ℝ) :=
  ∀ {q : ℝ} {l : ℕ} (L : Layout F q v l), Avoid L D →
    ∀ x : Fin l → Slot.Local F q, Flow.Plain (L.assemble x).val →
      R (Slot.point θ (L.assemble x)) =
        H (encoded Δ (Slot.shrinkBy (wide N) (L.assemble x).val))

theorem on_grid (g : Letter.Period.Magnetic.Initial.Layout F u q)
    (h : Prints θ R D Δ N H) (hl : Avoid L D) :
    OnPoints g θ Δ (fun i => wide N * L.scale i) (fun i => (wide N).val • L.center i)
      vacant H (fun Y => R (L.product θ hA hu Y)) := by
  intro x hx
  dsimp only
  let w := fun j => g.graph (x j)
  have hp : Flow.Plain (L.assemble w).val :=
    stack_plain _ (fun j => placed_plain g (L.scale j) (L.center j) (hx j))
  rw [L.product_point,h L hl _ hp,vacant_integral,mul_one]
  refine congrArg H ((encoded_stack Δ (wide N) (L.families w)).trans ?_)
  exact prod_congr rfl fun i _ =>
    encode_place g Δ (wide N) (L.scale i) (L.center i) (hx i)

include hμ in
theorem base
    (hw : Letter.Period.Magnetic.Initial.Admissible F θ Δ) (hr : Represents g θ Δ Y U)
    (hm : FirstZero.RegularLaw μ) (ht : Tested R)
    (he : Prints θ R (perimeter F N s V) Δ N H)
    (hO : Contains V s O) (hZ : Reading μ O H Z) :
    Observes θ hA hu R (perimeter F N s V) Δ μ Y U
      (fun ω => Z (Letter.Packet.Sensor.D Δ N ω)) := by
  intro n L hL w hw' a
  have hf : Separate (F := F) (u := u) (n := n)
      (fun x => R (L.product θ hA hu x)) := by
    obtain ⟨t,ht⟩ := ht
    simp only [ht]
    exact fun y j => product_tested L θ hA hu y j t
  exact trace hμ hZ hw hr hm hf (on_grid L θ hA hu R g he hL)
    (contained g hO hL) hw' a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
