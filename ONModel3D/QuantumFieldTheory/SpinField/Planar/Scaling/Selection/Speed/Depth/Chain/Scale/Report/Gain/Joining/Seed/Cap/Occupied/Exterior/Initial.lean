module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Limit

/-! Read all initial probabilities from compact magnetic polynomials in the permitted cells, with a fixed external factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior

open Network Network.Flow Finset MeasureTheory Critical Reference
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested Admissible Represents Moments)
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Recovery.Seed (product_normal separate_eq)
open Letter.Period.Magnetic.Recovery
open Network.Flow.Slot (Mass Local)
open Precision.Visit (Same together displacement)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v q B Δ : ℝ} {n k : ℕ}
    {D : Set (Point 2)} {L : Layout F u v n}
    {θ : Wide} {hA : 1 ≤ F.protect} {hu : u < 1/2}
    {o : F.Tables} {R : Mass F v →L[ℝ] ℝ}

open Letter.Period.Magnetic.Report (Step vacuum)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Sensor (step Approaches)
open Precision.Visit (Advances update_array read_children conditional read_integrable viewed
  read_equal flatten_word)

variable {m : ℕ} {A Θ : Type} [Fintype A] [Fintype Θ] {σ : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Channel (width m) A} {μ : FieldLaw 2}
    {Y : A → Mass F u} {U : Reader A} {Z : Field 2 → ℝ}
    (hμ : Stress.ConformalLaw μ Δ)
    (hR : Admits D B θ o hA hu R) (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r)

open Letter.Period.Magnetic.Initial (Polynomial joint)
variable {g : Letter.Period.Magnetic.Initial.Layout F u q}

def Reads (D : Set (Point 2)) (B : ℝ) (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (R : Mass F v →L[ℝ] ℝ) (Δ : ℝ) (μ : FieldLaw 2)
    (g : Letter.Period.Magnetic.Initial.Layout F u q) (hw : Letter.Period.Magnetic.Initial.Admissible F θ Δ)
    (Z : Field 2 → ℝ) : Prop :=
  ∀ {n : ℕ} (L : Layout F u v n), Inside D B L → ∀ w : Fin n → Field 2 → Field 2,
    (∀ i, View μ Δ (L.scale i) (L.center i) (w i)) → ∀ p : Fin n → Letter.Period.Magnetic.Initial.Polynomial q,
      R (L.product θ hA hu (fun i => (p i).mass g hw)) =
        ∫ ω, (∏ i, (p i).value (w i ω)) * Z ω ∂μ.toMeasure

include hR in
theorem initial (hw : Letter.Period.Magnetic.Initial.Admissible F θ Δ) (hr : Letter.Period.Magnetic.Initial.Represents g θ Δ Y U)
    (hm : FirstZero.RegularLaw μ) (hZ : Letter.Period.Magnetic.Initial.Moments μ Z)
    (he : Reads D B θ hA hu R Δ μ g hw Z) :
    Measures D B θ hA hu R Δ μ Y U Z := by
  intro n L hL w hv a
  exact Letter.Period.Magnetic.Initial.joint hw hr hm a (fun i => (hv i).preserves) (hR.separate L) hZ (he L hL w hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior
end
