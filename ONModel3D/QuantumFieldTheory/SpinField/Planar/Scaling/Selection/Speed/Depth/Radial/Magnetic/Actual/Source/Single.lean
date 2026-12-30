module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! High moment estimate for a true layer, uniform over all lags.
The trajectory in the conclusion has no cutoff in its definition. -/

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

theorem single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ {m : ℕ}, 1 ≤ m → ∀ {C L : ℝ}, 0 < C → 0 < L →
    ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d₀ > (0:ℝ), ∃ D > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∃ A N : ℕ, ∀ {B : Type} [Fintype B] [MeasurableSpace B]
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
      ∀ {d : ℝ}, 0 < d → d ≤ d₀ → ∀ {a r j₀ : ℕ}, r ≤ core m j₀ →
      (width m:ℝ)^j₀ ≤ 2*(width m:ℝ)*(1+r) → ∀ {f : Word B r → ℝ} {e : ℝ}, 0 < e →
      lpNorm ((Hilbert.tests (q a)).expand (box r) f) ((N+1)*(2*(2*k)):ℕ) (q a).toMeasure ≤ e →
      (∀ g y, f (carryWord β g r y) = f y) → wordMean (q a) r f = 0 →
      let b := start m P U π a j₀ (fun w => f ((box r).restrict w))
      ∀ j, a ≤ j → j ≤ n+1 →
        Bound (q j) k d (D*(1+r)^A*exp (d*r)*e*ρ^(j-a))
          (h.run Λ a ((Hilbert.tests (q a)).expand (box r) f) b j) ∧
        (j < n+1 → ‖b j‖ ≤ D*(1+r)^A*exp (d*r)*e*ρ^(j-a)) := by
  obtain ⟨δ₁,hδ₁,hsup⟩ := sup_decay (E := E) hν hH hp
  obtain ⟨δ₂,hδ₂,hpass⟩ := budget (E := E) hν hH hp
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun {m} hm {C L} hC hL k hk κ hκ => ?_⟩
  obtain ⟨d₁,hd₁,D₁,hD₁,ρ,hρ,A,hsup⟩ := hsup hm hC k hk κ hκ
  obtain ⟨d₂,hd₂,S,hS,D,hD,hpass⟩ := hpass hm hC k hk κ hκ
  let T := S*(1+D*L)+L
  have hT : 0 < T := by unfold T; positivity
  have hW : 0 < cost m L := zero_lt_one.trans_le (cost_one _ _)
  obtain ⟨γ,hγ,hγρ,N,hN⟩ := balance hρ (2*cost m L)
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,2*(D₁+T),by positivity,γ*ρ,hγρ,A,N,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η U π 𝒱 h hδ hη hvis Λ hΛ₀ hΛ hU hflat hc d hd hd₀ a r j₀
    hr hj₀ f e he hf hinv hz b j haj hj
  let Y := e*γ^(j-a)
  let g := bounded (q a) Y f
  have hY : 0 < Y := by unfold Y; positivity
  have hg := hsup h (hδ.trans (min_le_left _ _)) hη hvis hΛ hd (hd₀.trans (min_le_left _ _))
    (a := a) hr hj₀ (mul_pos two_pos hY) (bounded_bound (p := q a) hY.le f)
    (fun g y => bounded_carry Y g (hinv g) y) (bounded_mean Y f) j haj hj
  have hb := hpass h (hδ.trans (min_le_right _ _)) hη hvis hΛ₀ hΛ hU hflat d hd
    (hd₀.trans (min_le_right _ _))
  have hrest := cut_rest hγ he (by omega : 0 < 2*(2*k)) hz hf (j-a)
  obtain ⟨h₁,h₂⟩ := hb.layer hk hd hS hD hL hν hc haj hj hr f g hrest hg.1
  have hP : (1:ℝ) ≤ (1+(r:ℝ))^A := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  refine ⟨h₁.mono le_rfl le_rfl ?_,fun hj' => ?_⟩
  · exact balance_bound hγ (by positivity) hN he (by positivity) hP (Real.exp_pos _)
      (show S*(1+D*L) ≤ T from le_add_of_nonneg_right hL.le)
  · refine (h₂ hj').trans ((add_le_add (hg.2 hj') le_rfl).trans ?_)
    rw [← mul_assoc L]
    exact balance_bound hγ hW.le ((by linarith only [hW] : cost m L ≤ 2*cost m L).trans hN) he
      hL hP (Real.exp_pos _) (show L ≤ T from le_add_of_nonneg_left (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source
