module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Change
import Mathlib.Tactic.Linarith

/-! One coefficient controls the entire family of mixed products. The threshold is chosen after the geometric sparsity parameters have been fixed. -/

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

variable {κ : Type} {l : Filter κ} {P : κ → FieldLaw 2}
    {U : κ → Reader (A × Tag.Bits)} {p₀ : κ → Letters (A × Tag.Bits)}
    {Δ : κ → ℝ} {M : ℝ}

theorem Placement.bill_eq [Fintype I] [DecidableEq I]
    (h : Placement m g a z r₀) (F : Finset I) : bill (h.choose F) = cost m g a := by
  unfold bill cost
  congr 1
  · funext i
    unfold Placement.choose
    split <;> rfl
  funext i
  unfold Placement.choose
  split <;> rfl

theorem priced (m g : ℕ) (M : ℝ) (hC : 1 ≤ C)
    (hμ : ∀ᶠ s in l, Stress.ConformalLaw (P s) (Δ s))
    (hq : ∀ᶠ s in l, (U s).sensor.draw (P s) = p₀ s)
    (hr : ∀ᶠ s in l, Restores (P s) (fun n => fine (Δ s) n (U s)))
    (hm : ∀ᶠ s in l, Moments (P s))
    (hv : ∀ᶠ s in l, Meet.Restart.Tight (U s))
    (hd : ∀ᶠ s in l, 0 ≤ Δ s ∧ Δ s ≤ 1)
    (ha : ∀ᶠ s in l, Markov (P s))
    (ht : 4 ≤ t) (hη : 0 < η) (hρ : 0 < ρ) (hs : t^2 * ρ < 1)
    (hD : 0 ≤ D) (he : ∀ᶠ s in l, Paid (p₀ s) t η ρ D) :
    ∃ B ≥ (1:ℝ), ∀ᶠ s in l, Budget (P s) (U s) (Δ s) M →
      ∀ ℓ > (0:ℝ), ℓ⁻¹ ≤ C → Priced (P s) (U s) (Δ s) ℓ m g C B := by
  obtain ⟨b,hb,hb',hM⟩ := threshold M (half_pos hη) ht
  refine ⟨2*C+renorm D t ρ b,by linarith only [hC,renorm_nonneg hD ht hρ hs b],?_⟩
  filter_upwards [hμ,hq,hr,hm,hv,hd,ha,he] with s hμ hq hr hm hv hd ha he
  intro hL ℓ hl hℓ I _ _ a z D₀ u r₀ hz hD₀ hu F S
  have hp : Wide (hz.choose F) := hz.wide F
  apply change hz hd.1 hd.2 hC hl hℓ hD₀ hu F S (t := t)
  rw [← hz.bill_eq F]
  exact priced_second ha hv hp ht hd.2 hb hρ hs hD
    (fun _ hd => paid_field hμ hq hr hm hL ht hb' hη hM he hp hd) S

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
