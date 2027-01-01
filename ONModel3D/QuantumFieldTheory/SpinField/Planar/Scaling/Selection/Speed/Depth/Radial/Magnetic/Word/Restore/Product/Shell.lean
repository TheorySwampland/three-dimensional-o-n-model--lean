module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Arrangement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise.Draw

/-! A finite report estimate for disjoint strings of annuli controls the upper level sets of the actual projected field readings. The draws at all finer resolutions have the same law. -/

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

def Sparse {A : Type} [MeasurableSpace A] (q : Letters A) (t η ρ : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (z : I → Point 2) (R : I → ℝ),
    (∀ i, 0 < R i) →
    (∀ i k, i ≠ k → 15 * (R i + R k) ≤ radius (z i - z k)) →
    ∀ d : I → ℕ, ∃ᶠ n in atTop, Shield.Raw.Gate.Finite q n
      (strips z R t d) η (ρ ^ (Fintype.card (Position d)))

theorem sparse_field (hμ : Stress.ConformalLaw μ δ) (hq : V.sensor.draw μ = q)
    (hr : Restores μ (fun n => fine δ n V)) (hm : Moments μ)
    (hv : Budget μ V δ C) (ht : 4 ≤ t) (hb : 0 < b)
    (hη : 0 < η) (hC : C^2 ≤ b^2 * (η/2)) (hs : Sparse q t η ρ) :
    Concentration μ V δ ht b ρ := by
  intro I _ p hp d hd
  let X : Position d → Field 2 → ℝ := fun k => events μ V δ t b p k.1 k.2.val
  have h₀ := hs (fun i => (p i).x) (fun i => (p i).R)
    (fun i => (p i).start) hp.centers d
  have h₁ (k : Position d) : Measurable[info (strips (fun i => (p i).x)
      (fun i => (p i).R) t d k)] (X k) :=
    (flag_measurable ((p k.1).measured μ V δ t k.2.val) b).mono
      (info_mono ((p k.1).strip_contains ht _)) le_rfl
  have h₂ (k : Position d) (x : Field 2) : 0 ≤ X k x ∧ X k x ≤ 1 := by
    unfold X events flag
    split <;> simp
  have h₃ (k : Position d) : (∫ ω, X k ω ∂μ.toMeasure) ≤ η/2 :=
    (p k.1).rare hv ht (k.2.isLt.trans_le (hd _)) hb hC
  have h := recover hr hm (fun n => (mapped hμ n V).trans hq) h₁ h₂ h₃ hη h₀
  simpa only [Shield.Frontier.moment,Shield.Frontier.reading,X,position_product,
    position_count] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
