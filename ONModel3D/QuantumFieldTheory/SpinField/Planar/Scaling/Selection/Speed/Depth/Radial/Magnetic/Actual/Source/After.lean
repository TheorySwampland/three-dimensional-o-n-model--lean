module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Drive
import Mathlib.Tactic.Positivity

/-! Start all responses one step after the initial law, at the first genuine column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open NonGaussian (betaChi)
open Meet.Reading (Hilbert)
open Real (exp)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Spin
open Chain.Scale.Report.Gain.Carrier.Feedback
open Recovery.Layer.Band (Tree.Visits)
open Recovery.Layer.Band.Tree (one combine extent power width_extent width_combine)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical ENNReal

local notation "Ω" => SpinConfiguration 2
open Meet.Green

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    {m s n : ℕ} {K : Channel (width m) B} {c : Law B}
    {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)}
    {q : ℕ → Letters B} {κ δ C η : ℝ} {U : ℕ → E → Ω → ℝ} {π : ℕ → (Ω → ℝ) → E}
    {𝒱 : ℕ → Set (Ω → B → ℝ)} (h : Stage ν m s n K c β ℓ P q κ δ C η U π 𝒱)

def amount (m n : ℕ) (P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)) (U : ℕ → E → Ω → ℝ)
    (π : ℕ → (Ω → ℝ) → E) (z : ℕ → ∀ r, Word B r → ℝ) (i j : ℕ) : E :=
  removed m n P U π (i+1) (z i) (j+1)

def waves (Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)) (z : ℕ → ∀ r, Word B r → ℝ) (i j : ℕ) :
    Hilbert (q (j+1)) :=
  h.run Λ (i+1) (summed (q (i+1)) (z i)) (removed m n P U π (i+1) (z i)) (j+1)

variable {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}
    {M : ℕ → ℕ → E →ₗ[ℝ] E} {L : ∀ _ j : ℕ, E →ₗ[ℝ] Hilbert (q (j+1))}
    {b : ℕ → ℕ → E} {W : ∀ _ j : ℕ, Hilbert (q (j+1))} {Z : ∀ j : ℕ, Hilbert (q (j+1))}

theorem after (h₀ : Couple.Expansion (q := fun i => q (i+1)) (n := n)
    (fun i => h.homogeneous (i+1)) (fun i => (h.reported (i+1)).entries_pos)
    (fun i hi => h.push (i+1) (by omega)) (fun i => Λ (i+1)) M L Z b W)
    (z : ℕ → ∀ r, Word B r → ℝ) :
    Couple.Expansion (q := fun i => q (i+1)) (n := n)
      (fun i => h.homogeneous (i+1)) (fun i => (h.reported (i+1)).entries_pos)
      (fun i hi => h.push (i+1) (by omega)) (fun i => Λ (i+1)) M L
      (fun i => summed (q (i+1)) (z i)) (amount m n P U π z) (waves h Λ z) := by
  refine ⟨h₀.first,h₀.next,fun i _ => h.run_start _ _ _,fun i j hj hij => ?_⟩
  rw [waves,h.run_step (Nat.succ_le_succ hij),h.next_eq (show j+1 < n+1 by omega)]
  rfl

theorem drive_after {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ {m : ℕ}, 1 ≤ m → ∀ {C L : ℝ}, 0 < C → 0 < L →
    ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d₀ > (0:ℝ), ∃ γ₀ > (0:ℝ),
    ∃ N : ℕ, ∀ d, 0 < d → d ≤ d₀ → ∀ γ ∈ Set.Ioo (0:ℝ) γ₀,
    ∃ D > (0:ℝ), ∀ {B : Type} [Fintype B] [MeasurableSpace B]
      [MeasurableSingletonClass B] [Nonempty B] {s n : ℕ} {K : Channel (width m) B} {c : Law B}
      {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)}
      {q : ℕ → Letters B} {δ η : ℝ} {U : ℕ → E → Ω → ℝ} {π : ℕ → (Ω → ℝ) → E}
      {𝒱 : ℕ → Set (Ω → B → ℝ)} (h : Stage ν m s n K c β ℓ P q κ δ C η U π 𝒱), δ ≤ δ₀ →
      2*((width m:ℝ)^3*H*η) ≤ 1 → (∀ a t : ℕ, a+t < n+1 → ∀ i ≥ 4, Tree.Visits ν (q a).toMeasure id
        (power (Terminal.rule h.interior) t) i δ) →
      ∀ {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}, Λ 0 = 0 → (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν
        (Λ (i+1) x) (spread (grid (width (ℓ i)) m) (U i x)) fun _ _ => 0) →
      (∀ i < n, ∀ x, U i x ∈ Even ν) → (∀ g b, c.mass (β g b) = c.mass b) →
      (∀ i < n, Charge ν (width (ℓ i)) L (U i) (π i)) →
      ∀ {o : ℕ} {z : ℕ → ∀ r, Word B r → ℝ} {d' τ : ℝ}, 2*d ≤ d' → 0 < τ →
      (∀ i ≤ n, Admissible β (q (i+1)) ((N+1)*(2*(2*k))) d' (τ*discount γ (i-o)) (z i)) →
      Drive (fun i => q (i+1)) (amount m n P U π z) (waves h Λ z) n o k d γ (D*τ) := by
  obtain ⟨δ₀,hδ₀,hinput⟩ := input (E := E) hν hH hp
  refine ⟨δ₀,hδ₀,fun {m} hm {C L} hC hL k hk κ hκ => ?_⟩
  obtain ⟨d₀,hd₀,ρ,hρ,N,hinput⟩ := hinput hm hC hL k hk κ hκ
  obtain ⟨γ₀,hγ₀,hfast⟩ := threshold hρ
  refine ⟨d₀,hd₀,γ₀,hγ₀,N,fun d hd hd₁ γ hγ => ?_⟩
  obtain ⟨D,hD,hinput⟩ := hinput d hd hd₁
  have ht := hfast γ hγ
  refine ⟨gain D ρ γ,gain_pos hD ht,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η U π 𝒱 h hδ hη hvis Λ hΛ₀ hΛ hU hflat hc o z d' τ hd' hτ hz
  have h₁ (i j : ℕ) (hi : i ≤ j) (hj : j ≤ n) :
      Bound (q (j+1)) k d (D*(τ*discount γ (i-o)*ρ^(j-i))) (waves h Λ z i j) ∧
      (j < n → ‖amount m n P U π z i j‖ ≤ D*(τ*discount γ (i-o)*ρ^(j-i))) := by
    have h₂ := hinput h hδ hη hvis hΛ₀ hΛ hU hflat hc hd'
      (mul_pos hτ (discount_pos γ (i-o))) (a := i+1) (hz i (hi.trans hj)) (j+1)
      (Nat.succ_le_succ hi) (Nat.succ_le_succ hj)
    rw [Nat.succ_sub_succ_eq_sub] at h₂
    exact ⟨h₂.1,fun hh => h₂.2 (Nat.succ_lt_succ hh)⟩
  refine ⟨fun j hj => ?_,fun j hj => ?_⟩
  · exact force_bound hγ.1.le hρ.1.le ht hD.le hτ.le fun i hi => (h₁ i j hi hj.le).2 hj
  · exact direct_bound (q := fun i => q (i+1)) (W := waves h Λ z) (j := j) (o := o) hk hd hγ.1.le hρ.1.le ht hD.le hτ.le fun i hi => (h₁ i j hi hj).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source
end
