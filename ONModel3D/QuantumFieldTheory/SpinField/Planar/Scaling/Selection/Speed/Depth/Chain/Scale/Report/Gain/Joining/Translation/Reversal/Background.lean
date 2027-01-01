module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Axis

/-! A real-axis forest identity gives an analytic reading on the same disk as the background path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Translation.Packet (allowance capacity weight)
open Precision.Count (constant fee fee_pos degree neighbors)
variable {L D₀ a K C κ ρ : ℝ}

variable {g : Finset Site → ℂ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a₀ : Finset Site → ℂ} {f : Finset Site → E} {Y Z : Finset Site}

open Reference.Gas (difference)
variable {X₀ : Finset Site}



open Network Network.Flow
open Acceleration.Support (Space Fiber)
open Acceleration.Scalar (Hull)
open Precision.Forest (totalPrice operator operator_norm operator_point)

variable {ι : Type} {Φ : Frame ι} {η : Wide} {T : Finset (Finset Site)}
    {ω : Finset Site → ℂ} {v₀ : ℂ}

variable {G : ℂ → Finset Site → ℂ} {F : ℂ → ℂ}

open Acceleration.Bundle (Activity view)
variable {A : ℝ} {y : Hull (Activity Φ u r)}

variable {P₁ : Fin T.card → Finset Site}
    {p₁ : ℂ → Hull (Activity Φ u r)}
    {p₂ : ℝ → Activity Φ u r}

theorem Axis.extend_on (h : Axis Φ u r A T p₂ F)
    (hp : ∀ t ∈ ball (0:ℂ) s, AnalyticAt ℂ p₁ t)
    (hr : ∀ᶠ x : ℝ in 𝓝 0, p₁ x = Acceleration.Scalar.embed _ (p₂ x)) :
    ∃ f : ℂ → ℂ, (∀ z ∈ ball (0:ℂ) s, AnalyticAt ℂ f z) ∧
      ∀ᶠ x : ℝ in 𝓝 0, f x = F x := by
  obtain ⟨η,e,R₀,he⟩ := h
  refine ⟨fun z => forest (T := T) A R₀ (p₁ z),
    fun z hz => forest_regular (T := T) R₀ (hp z hz),?_⟩
  filter_upwards [he,hr] with x hx hx'
  rw [hx,hx',forest_real]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
