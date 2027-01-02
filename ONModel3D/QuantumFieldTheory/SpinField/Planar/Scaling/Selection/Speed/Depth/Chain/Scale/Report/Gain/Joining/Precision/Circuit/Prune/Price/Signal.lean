module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Price.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose one cost per leg before the field and its spots. The volume rate is exactly the one paid by the annular test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical (Spacing)
open Reference
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band within beyond)
open Recovery.Strong.Magnetic (info info_le info_mono)
open SiteData (shadow)
open Meet.Marker (word Second)
open scoped Classical

variable {μ : FieldLaw 2} {X Y Z W : Field 2 → ℝ}
    {x y : Point 2} {r R D C δ : ℝ}

open Network.Diagram (radius_triangle radius_distance_comm)

variable {t : ℝ} {j n : ℕ}
open Recovery.Letter
open SiteData (motif motif_measurable motif_le local_motif shadow_le Budget)
variable {A : Type} [Fintype A] {V : Reader (A × Tag.Bits)} {b : ℝ}
open Meet.Marker (mix portions)
open Meet.Calibration (normalized)
open SiteData (point unit)
open Real
variable {I : Type} {m g : ℕ} {a : I → Signal.Mark} {z : I → Point 2}
    {r₀ : Spacing} {D₀ u : I → ℝ} {ℓ B : ℝ}

open Chain.Scale.Report.Gain.Joining

variable {η ρ : ℝ} {p : I → Spot} {d : I → ℕ}

open Shield.Raw.Gate (recover)
open Noise (fine mapped)
open Division (Restores Moments)

variable [Nonempty (A × Tag.Bits)] [MeasurableSpace (A × Tag.Bits)]
    [MeasurableSingletonClass (A × Tag.Bits)] {q : Letters (A × Tag.Bits)}


def Squares (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ t D K : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → Spot), Wide p →
    MemLp (word univ (fun i => (p i).read μ V δ t 0)) 2 μ.toMeasure ∧
    (∫ ω, (word univ (fun i => (p i).read μ V δ t 0) ω)^2 ∂μ.toMeasure) ≤
      exp (D * bill p + K * Fintype.card I)

theorem paid_second (M : ℝ)
    (ht : 4 ≤ t) (hη : 0 < η) (hρ : 0 < ρ) (hs : t^2 * ρ < 1) :
    ∃ K ≥ (0:ℝ), ∀ {μ : FieldLaw 2} {δ D : ℝ} {V : Reader (A × Tag.Bits)}
      {q : Letters (A × Tag.Bits)},
      Stress.ConformalLaw μ δ → V.sensor.draw μ = q →
      Restores μ (fun n => fine δ n V) → Moments μ →
      Meet.Restart.Tight V → δ ≤ 1 → Markov μ → Paid q t η ρ D →
      Budget μ V δ M → Squares μ V δ t D K := by
  obtain ⟨b,hb,hb',hM⟩ := threshold M (half_pos hη) ht
  refine ⟨renorm 0 t ρ b,renorm_nonneg le_rfl ht hρ hs b,?_⟩
  intro μ δ D V q hμ hq hr hm hv hd ha he hL I _ p hp
  exact priced_square ha hv hp ht hd hb hρ hs
    (fun _ hi => paid_field hμ hq hr hm hL ht hb' hη hM he hp hi) univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
