module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Forest

/-! It suffices to identify the scalar packet with the unstripped forest on the real axis before any need for a Taylor expansion. -/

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

def Axis (Φ : Frame ι) (u r A : ℝ) (T : Finset (Finset Site))
    (p : ℝ → Activity Φ u r) (f : ℂ → ℂ) :=
  ∃ (η : Wide) (e : Fin T.card ≃ ↥T)
    (R₀ : Precision.Forest.Read (totalPrice Φ u r (fun i => (e i).val) η)),
    ∀ᶠ x : ℝ in 𝓝 0, f x = ↑(operator R₀ fun i => view Φ u r A (e i).val (p x))

theorem Axis.snapshot (h : Axis Φ u r A T p₂ F)
    (hT : Acceleration.Register.Packet H T)
    (hA : 0 < A) (hs : 0 < s) (hL : 0 < L)
    (hp : ∀ t ∈ closedBall (0:ℂ) s, AnalyticAt ℂ p₁ t)
    (hr : ∀ᶠ x : ℝ in 𝓝 0, p₁ x = Acceleration.Scalar.embed _ (p₂ x))
    (hb : ∀ t : ℂ, ‖t‖ = s → ‖p₁ t‖ ≤ L*s*(1/4)^j) :
    Snapshot Φ (feeAt (8*L) (A⁻¹/s) (j+1)) T s F := by
  obtain ⟨η,e,R₀,he⟩ := h
  refine ⟨fun z => forest (T := T) A R₀ (p₁ z),
    fun t ht => forest_regular (T := T) R₀ (hp t ht),?_,?_⟩
  · filter_upwards [he,hr] with x hx hx'
    rw [hx,hx',forest_real]
  intro t ht
  refine ⟨u,r,η,e,_,R₀,fun i => slot Φ u r A (e i).val (p₁ t),?_,rfl⟩
  exact fun i => slot_payment hA hs hL ht (hT.connected _ (e i).property).1 (hb _ ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
