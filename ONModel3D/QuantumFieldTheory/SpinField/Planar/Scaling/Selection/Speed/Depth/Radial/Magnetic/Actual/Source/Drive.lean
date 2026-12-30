module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Weight
import Mathlib.Tactic.Positivity

/-! Uniform source bounds with the moment chosen before the time tilt. -/

public section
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

/-- Bound for the right hand side of the low equation and the
direct response in the letter space. -/
structure Drive {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E : Type*} [NormedAddCommGroup E] (q : ℕ → Letters A) (b : ℕ → ℕ → E)
    (W : ∀ _ j : ℕ, Hilbert (q j)) (n o k : ℕ) (d γ D : ℝ) : Prop where
  low : ∀ j < n, ‖force b j‖ ≤ D*discount γ (j-o)
  high : ∀ j ≤ n, Bound (q j) k d (D*discount γ (j-o)) (direct W j)

theorem threshold {ρ : ℝ} (h : ρ ∈ Set.Ioo (0:ℝ) 1) :
    ∃ γ₀ > (0:ℝ), ∀ γ ∈ Set.Ioo (0:ℝ) γ₀, ρ*exp γ < 1 := by
  refine ⟨-Real.log ρ,neg_pos.mpr (Real.log_neg h.1 h.2),fun γ hγ => ?_⟩
  have ht := Real.exp_lt_exp.mpr hγ.2
  rw [Real.exp_neg,Real.exp_log h.1,← one_div] at ht
  exact (lt_div_iff₀' h.1).mp ht

theorem drive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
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
      (∀ i ≤ n+1, Admissible β (q i) ((N+1)*(2*(2*k))) d' (τ*discount γ (i-o)) (z i)) →
      Drive q (fun i => removed m n P U π i (z i)) (series h Λ z) (n+1) o k d γ (D*τ) := by
  obtain ⟨δ₀,hδ₀,hinput⟩ := input (E := E) hν hH hp
  refine ⟨δ₀,hδ₀,fun {m} hm {C L} hC hL k hk κ hκ => ?_⟩
  obtain ⟨d₀,hd₀,ρ,hρ,N,hinput⟩ := hinput hm hC hL k hk κ hκ
  obtain ⟨γ₀,hγ₀,hfast⟩ := threshold hρ
  refine ⟨d₀,hd₀,γ₀,hγ₀,N,fun d hd hd₁ γ hγ => ?_⟩
  obtain ⟨D,hD,hinput⟩ := hinput d hd hd₁
  have ht := hfast γ hγ
  refine ⟨gain D ρ γ,gain_pos hD ht,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η U π 𝒱 h hδ hη hvis Λ hΛ₀ hΛ hU hflat hc o z d' τ hd' hτ hz
  have h₁ (i) (hi : i ≤ n+1) := hinput h hδ hη hvis hΛ₀ hΛ hU hflat hc hd'
    (mul_pos hτ (discount_pos γ (i-o))) (hz i hi)
  refine ⟨fun j hj => ?_,fun j hj => ?_⟩
  · exact force_bound hγ.1.le hρ.1.le ht hD.le hτ.le fun i hi =>
      (h₁ i (hi.trans hj.le) j hi hj.le).2 hj
  · exact direct_bound hk hd hγ.1.le hρ.1.le ht hD.le hτ.le fun i hi =>
      (h₁ i (hi.trans hj) j hi hj).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source
