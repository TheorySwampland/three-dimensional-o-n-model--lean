module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Background

/-! The empty normalized column is one. Every other reference column includes its support power before continuation. -/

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

theorem reference (G₀ : ℝ → Finset Site → ℂ)
    (h : ∀ X ⊆ X₀, X.Nonempty →
      Axis Φ u r A (split H X) p₂ (fun t => t^X.card * G₀ t.re X))
    (hp : ∀ t ∈ ball (0:ℂ) s, AnalyticAt ℂ p₁ t)
    (hr : ∀ᶠ x : ℝ in 𝓝 0, p₁ x = Acceleration.Scalar.embed _ (p₂ x)) :
    ∃ F : ℂ → Finset Site → ℂ, (∀ z, F z ∅ = 1) ∧
      (∀ t ∈ ball (0:ℂ) s, Local t X₀ F) ∧
      ∀ X ⊆ X₀, X.Nonempty → ∀ᶠ x : ℝ in 𝓝 0, F x X = (x:ℂ)^X.card * G₀ x X := by
  have hs (X : Finset Site) :
      ∃ f : ℂ → ℂ, (∀ z ∈ ball (0:ℂ) s, AnalyticAt ℂ f z) ∧
        (X = ∅ → ∀ z, f z = 1) ∧
        (X ⊆ X₀ → X.Nonempty → ∀ᶠ x : ℝ in 𝓝 0, f x = (x:ℂ)^X.card * G₀ x X) := by
    by_cases hx : X ⊆ X₀ ∧ X.Nonempty
    · obtain ⟨f,hf,he⟩ := (h X hx.1 hx.2).extend_on hp hr
      exact ⟨f,hf,fun hh => (hx.2.ne_empty hh).elim,fun _ _ => he⟩
    exact ⟨fun _ => 1,fun _ _ => analyticAt_const,fun _ _ => rfl,
      fun hh hn => (hx ⟨hh,hn⟩).elim⟩
  choose f hf using hs
  exact ⟨fun z X => f X z,(hf ∅).2.1 rfl,fun z hz X _ => (hf X).1 _ hz,
    fun X => (hf X).2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
