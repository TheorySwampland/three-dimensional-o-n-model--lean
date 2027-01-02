module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Volume.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Certified

/-! A simultaneous polynomial reading away from the fixed diagram suffices for every actual initial word. Only moments of this one exterior density are required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic

open Network Network.Flow Finset Critical MeasureTheory
open Reference (Reader Channel)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested Moments product_tested Polynomial)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Recovery
open Letter.Packet.Sensor (step)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Slot (Mass)
open Shield.Spectator
open Shield.Spectator.Placed (Avoid Observes Keeps)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u q v Δ d σ : ℝ}
    {n m : ℕ} (L : Layout F u v n) (S : Step F u Δ σ m A Θ)
    {K : Reference.Channel (width m) A} {μ : FieldLaw 2} (hμ : Stress.ConformalLaw μ d)
    {D : Set Item} (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (R : Mass F v →L[ℝ] ℝ) {Y : A → Mass F u} {U : Reader A} {Z : Field 2 → ℝ}
    {w : Fin n → Field 2 → Field 2} (hw : ∀ i, View μ d (L.scale i) (L.center i) (w i))
    (o : F.Tables) (hv : v < 1/2) (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hR : Keeps hA hv θ o D R) (hc : Meet.Mixing.Interior K) (hk : S.weights.Realizes K S.mark S.r)

set_option maxHeartbeats 1400000

open Letter.Period.Magnetic

variable {a : Initial.Layout F u q}

def products (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (R : Mass F v →L[ℝ] ℝ) (D : Set Item) (μ : FieldLaw 2)
    (a : Initial.Layout F u q) (ha : Initial.Admissible F θ d) (Z : Field 2 → ℝ) :=
  ∀ n : ℕ, ∀ L : Layout F u v n, Avoid L D → ∀ w : Fin n → Field 2 → Field 2,
    (∀ i, View μ d (L.scale i) (L.center i) (w i)) → ∀ p : Fin n → Polynomial q,
      R (L.product θ hA hu (fun i => (p i).mass a ha)) =
        ∫ ω, (∏ i, (p i).value (w i ω)) * Z ω ∂μ.toMeasure

theorem initial (ha : Initial.Admissible F θ d) (hr : Initial.Moving.Realized a θ d Y U μ)
    (hm : Initial.Moving.Bounded q μ) (ht : Tested R) (hZ : Moments μ Z)
    (hp : products θ hA hu R D μ a ha Z) :
    Observes θ hA hu R D d μ Y U Z := by
  intro n L hl w hw b
  have hf : Separate (F := F) (u := u) (n := n)
      (fun x => R (L.product θ hA hu x)) := by
    obtain ⟨t,ht⟩ := ht
    simp only [ht]
    exact fun y j => product_tested L θ hA hu y j t
  exact Initial.Moving.joint ha hr hm b (fun i => (hw i).preserves) hf hZ (hp n L hl w hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic
end
