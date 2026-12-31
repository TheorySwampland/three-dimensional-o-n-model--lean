module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Retarget

/-! One floor and one disclosure list work for every corrected output
kernel within a factor of two of the original one. These choices
precede the sequence of trials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.History

open Filter Finset Carrier.Balance
open Carrier.Tier (Route kernel_floor)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {A F U : Type}
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {K : F → Law U} {b : U → A} {r : Route A F} {G : Book F U}

theorem uniform_records (t : Track A r K b G) :
    ∃ l : List (Stage (F × U)), Disclosure (b ∘ Prod.snd) l ∧ Matches l K G ∧
      ∃ δ > (0:ℝ), ∀ H : F → Law A,
        (∀ w a, (r.kernel w).mass a / 2 ≤ (H w).mass a) →
        ∀ w u, δ ≤ (retarget t H w).mass u := by
  obtain ⟨l,hd,hm⟩ := records t
  obtain ⟨κ,hκ,hK⟩ := kernel_floor K
  obtain ⟨ρ,hρ,hk⟩ := kernel_floor r.kernel
  refine ⟨l,hd,hm,κ*(ρ/2),mul_pos hκ (half_pos hρ),fun H hH => ?_⟩
  exact retarget_lower t H (half_pos hρ) hK (fun w a =>
    (div_le_div_of_nonneg_right (hk w a) (by norm_num : (0:ℝ) ≤ 2)).trans (hH w a))

open Reference Recovery.Letter
open Carrier.Contact (Words)

variable {m : ℕ} {ι : Type*} {L : Filter ι}
    {B : Word A m → Law U} {r' : Route A (Word A m)} {G' : Book (Word A m) U}
    {p p' : ι → Letters A} {q : Letters A} {H : ι → Word A m → Law A}

theorem retarget_predicted (t : Track A r' B b G')
    {l : List (Stage (Word A m × U))} (h : Matches l B G')
    (μ : Schedule) (hp : Words L p q) (hp' : Words L p' q)
    (h₀ : ∀ i S y, 0 < entries (p i) S y) (h₀' : ∀ i S y, 0 < entries (p' i) S y)
    (h₁ : ∀ S y, 0 < entries q S y)
    (hk : ∀ x a, Tendsto (fun i => (H i x).mass a) L (𝓝 ((r'.kernel x).mass a)))
    (n : ℕ) (y : Word A n) :
    Tendsto (fun i => predicted b l μ (h₀ i) (h₀' i) (retarget t (H i)) n y)
      L (𝓝 (source μ r' q q h₁ h₁ n y)) :=
  predicted_limit t h μ hp hp' h₀ h₀' h₁ (retarget_limit t hk) n y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.History
end
