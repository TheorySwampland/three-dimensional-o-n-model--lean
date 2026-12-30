module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Expansion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Represent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The expansion of a sum of inputs along the chain. The kernels of the
removed functions and all inputs decay in every moment, together with
the coefficients which are read from them. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open NonGaussian (betaChi)
open Meet.Reading (Hilbert)
open Feedback Couple
open Recovery.Layer.Band (Tree.Visits)
open Recovery.Layer.Band.Tree (power)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Fintype I]

theorem Stage.expansion {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) {m : ℕ} (hm : 1 ≤ m)
    {C : ℝ} (hC : 0 < C) : ∃ δ₀ > (0:ℝ), ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d₀ > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∃ ρ₀ ∈ Set.Ioo (0:ℝ) 1, ∀ d, 0 < d → d ≤ d₀ → ∃ D > (0:ℝ), ∀ N : ℕ, ∃ S > (0:ℝ),
    ∀ {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B] {s n : ℕ}
      {K : Channel (width m) B} {c : Law B} {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ}
      {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {δ η : ℝ}
      {low : ℕ → (I → ℝ) → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → I → ℝ} {𝒱 : ℕ → Set (Ω → B → ℝ)}
      (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ →
      2*((width m:ℝ)^3*H*η) ≤ 1 → (∀ a t : ℕ, a+t < n+1 → ∀ i ≥ 4, Tree.Visits ν (q a).toMeasure id
        (power (Terminal.rule h.interior) t) i δ) →
      ∀ {Λ : ∀ i, (I → ℝ) →ₗ[ℝ] Hilbert (q i)}, Λ 0 = 0 → (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν
        (Λ (i+1) x) (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      (∀ i < n, ∀ x, low i x ∈ Even ν) → (∀ g b, c.mass (β g b) = c.mass b) →
      ∀ {z : ℕ → ∀ r, Word B r → ℝ} {d' : ℝ} {τ e : ℕ → ℝ}, 2*d ≤ d' → (∀ i ≤ n+1, 0 < e i) →
      (∀ i ≤ n+1, Admissible β (q i) ((N+1)*(2*(2*k))) d' (τ i) (z i)) →
      (∀ i ≤ n+1, (width m:ℝ)^(3*(n+1))*(S*(τ i*(2*τ i/e i)^N)) ≤ e i*ρ₀^(n+1)) →
      ∃ (M : ℕ → ℕ → (I → ℝ) →ₗ[ℝ] I → ℝ) (L : ∀ _ j : ℕ, (I → ℝ) →ₗ[ℝ] Hilbert (q j))
        (b : ℕ → ℕ → I → ℝ) (W : ∀ _ j : ℕ, Hilbert (q j)) (g : ℕ → ℕ → I → ∀ r, Word B r → ℝ)
        (w : ℕ → ℕ → ∀ r, Word B r → ℝ),
        Expansion h.homogeneous (fun i => (h.reported i).entries_pos) h.push Λ M L
          (fun i => summed (q i) (z i)) b W ∧
        (∀ j ≤ n+1, ∀ i < j, ∀ x, Decays (q j) (2*k) d (D*ρ^(j-i)) (g i j x) ∧
          summed (q j) (g i j x) = L i j (Pi.single x 1)) ∧
        (∀ j ≤ n+1, ∀ i ≤ j, Decays (q j) (2*k) d (D*(e i*ρ^(j-i))) (w i j) ∧
          summed (q j) (w i j) = W i j) ∧
        (∀ j < n+1, ∀ i < j, ∀ a, ‖M i j a‖ ≤ D*ρ^(j-i)*‖a‖) ∧
        (∀ j < n+1, ∀ i ≤ j, ‖b i j‖ ≤ D*(e i*ρ^(j-i))) := by
  obtain ⟨δ₀,hδ₀,h₀⟩ := Stage.expansion_recorded (I := I) hν hH hp hm hC
  refine ⟨δ₀,hδ₀,fun k hk κ hκ => ?_⟩
  obtain ⟨d₀,hd₀,ρ,hρ,ρ₀,hρ₀,h₁⟩ := h₀ k hk κ hκ
  refine ⟨d₀,hd₀,ρ,hρ,ρ₀,hρ₀,fun d hd hdd => ?_⟩
  obtain ⟨D,hD,h₂⟩ := h₁ d hd hdd
  refine ⟨D,hD,fun N => ?_⟩
  obtain ⟨T,hT,h₃⟩ := h₂ N
  refine ⟨T,hT,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η low coef 𝒱 h hδ hη hvis Λ hΛ₀ hΛ hlow hflat z d' τ e hd' he hz
    hsmall
  obtain ⟨M,L,b,W,g,w,_,h₄⟩ := h₃ h hδ hη hvis hΛ₀ hΛ hlow hflat hd' he hz hsmall
  exact ⟨M,L,b,W,g,w,h₄⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
