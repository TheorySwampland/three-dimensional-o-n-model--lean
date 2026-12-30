module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Split
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Represent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Decay of a symmetric input with small high moments. The number of
levels is limited only by a logarithm of its size, because the rest of
the cut gains any power of that size. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open NonGaussian (betaChi)
open Meet.Reading (Hilbert)
open Real (exp)
open Feedback
open Recovery.Layer.Band (Tree.Visits)
open Recovery.Layer.Band.Tree (power)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical ENNReal

local notation "Ω" => SpinConfiguration 2

/-- Layers which may be put into the chain. -/
structure Admissible {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (β : Group3 →* Equiv.Perm B)
    (p : Letters B) (k : ℕ) (d τ : ℝ) (z : ∀ r, Word B r → ℝ) : Prop where
  decays : Decays p k d τ z
  carry : ∀ r g y, z r (carryWord β g r y) = z r y
  mean : ∀ r, wordMean p r (z r) = 0

theorem Stage.input_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ {m : ℕ}, 1 ≤ m → ∀ {C : ℝ}, 0 < C →
    ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d₀ > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ d, 0 < d → d ≤ d₀ → ∃ D > (0:ℝ), ∀ N : ℕ, ∃ S > (0:ℝ),
    ∀ {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B] {s n : ℕ}
      {K : Channel (width m) B} {c : Law B} {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ}
      {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {δ η : ℝ}
      {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E} {𝒱 : ℕ → Set (Ω → B → ℝ)}
      (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ →
      2*((width m:ℝ)^3*H*η) ≤ 1 → (∀ a t : ℕ, a+t < n+1 → ∀ i ≥ 4, Tree.Visits ν (q a).toMeasure id
        (power (Terminal.rule h.interior) t) i δ) →
      ∀ {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}, (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν (Λ (i+1) x)
        (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      ∀ {a : ℕ} {z : ∀ r, Word B r → ℝ} {d' τ e : ℝ}, 2*d ≤ d' → 0 < e →
      Admissible β (q a) ((N+1)*(2*(2*k))) d' τ z →
      (width m:ℝ)^(3*(n+1))*(S*(τ*(2*τ/e)^N)) ≤ e*ρ^(n+1) →
      ∃ b : ℕ → E, ∀ j, a ≤ j → j ≤ n+1 →
        (∃ w, Decays (q j) (2*k) d (D*(e*ρ^(j-a))) w ∧
          summed (q j) w = h.run Λ a (summed (q a) z) b j) ∧
        (j < n+1 → ‖b j‖ ≤ D*(e*ρ^(j-a))) := by
  obtain ⟨δ₀,hδ₀,hfull⟩ := Stage.full_uniform (E := E) hν hH hp
  refine ⟨δ₀,hδ₀,fun {m} hm {C} hC k hk κ hκ => ?_⟩
  obtain ⟨d₀,hd₀,ρ,hρ,hfull⟩ := hfull hm hC k hk κ hκ
  refine ⟨d₀,hd₀,ρ,hρ,fun d hd hdd => ?_⟩
  obtain ⟨D,hD,hfull⟩ := hfull d hd hdd
  refine ⟨3*D,by positivity,fun N => ?_⟩
  obtain ⟨S,hS,hleft⟩ := leftover_decays hd le_rfl N
  refine ⟨S,hS,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η low coef 𝒱 h hδ hη hvis Λ hΛ a z d' τ e hd' he hz hsmall
  have hW : (1:ℝ) ≤ width m := by exact_mod_cast width_pos m
  have hz' : Decays (q a) ((N+1)*(2*(2*k))) (2*d) τ z := hz.decays.mono le_rfl hd' le_rfl
  have hτ : 0 ≤ τ := hz'.nonneg
  have hρn : 0 < e*ρ^(n+1) := mul_pos he (pow_pos hρ.1 _)
  obtain ⟨R,hR⟩ : ∃ R : ℕ, (width m:ℝ)^(3*(n+1))*(exp (-(d*R))*τ) ≤ e*ρ^(n+1) := by
    have h₁ : Filter.Tendsto (fun R : ℕ => (width m:ℝ)^(3*(n+1))*(exp (-(d*R))*τ)) Filter.atTop
        (nhds ((width m:ℝ)^(3*(n+1))*(0*τ))) := by
      refine (Filter.Tendsto.mul_const τ ?_).const_mul _
      refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
      exact tendsto_natCast_atTop_atTop.const_mul_atTop hd
    rw [zero_mul,mul_zero] at h₁
    exact (h₁.eventually (ge_mem_nhds hρn)).exists
  have hrest := hleft (R := R) (show 0 < 2*(2*k) by omega) hτ he hz' hz.mean
  obtain ⟨b,hb⟩ := hfull h hδ hη hvis hΛ (a := a) (R := R) (f := middle (q a) e d z)
    (g := leftover (q a) e d R z) he (fun r _ y => by
      refine (bounded_bound (by positivity) (z r) y).trans_eq ?_
      ring) (fun r _ v y => bounded_carry _ v (hz.carry r v) y) (fun r _ => bounded_mean _ (z r)) hrest
  have hsum : summed (q a) z = ∑ r ∈ range R, (Hilbert.tests (q a)).expand (box r)
      (middle (q a) e d z r)+summed (q a) (leftover (q a) e d R z) := by
    refine split_sum (k := 2*k) hd (by omega) (hz'.mono ?_ (by linarith only [hd]) le_rfl) hrest
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
  refine ⟨b,fun j haj hj => ?_⟩
  obtain ⟨⟨w,hw,hw'⟩,hb'⟩ := hb j haj hj
  rw [← hsum] at hw'
  have hle : j-a ≤ n+1 := by omega
  have hρj : ρ^(n+1) ≤ ρ^(j-a) := pow_le_pow_of_le_one hρ.1.le hρ.2.le hle
  have hmain : (width m:ℝ)^(3*(j-a))*(S*(τ*(2*τ/e)^N)+exp (-(d*R))*τ) ≤ 2*(e*ρ^(j-a)) := by
    have h₁ : (width m:ℝ)^(3*(j-a)) ≤ (width m:ℝ)^(3*(n+1)) :=
      pow_le_pow_right₀ hW (Nat.mul_le_mul_left 3 hle)
    have h₂ : 0 ≤ S*(τ*(2*τ/e)^N)+exp (-(d*R))*τ := by positivity
    have h₃ := mul_le_mul_of_nonneg_right h₁ h₂
    have h₄ := mul_le_mul_of_nonneg_left hρj he.le
    linarith only [h₃,h₄,hsmall,hR]
  have hpos : 0 ≤ e*ρ^(j-a) := mul_nonneg he.le (pow_nonneg hρ.1.le _)
  refine ⟨⟨w,hw.mono le_rfl le_rfl ?_,hw'⟩,fun hj' => (hb' hj').trans ?_⟩
  · have h₁ := mul_le_mul_of_nonneg_left hmain hD.le
    linarith only [h₁]
  · have h₁ := mul_nonneg hD.le hpos
    linarith only [h₁]

theorem Stage.input {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) {m : ℕ} (hm : 1 ≤ m)
    {C : ℝ} (hC : 0 < C) : ∃ δ₀ > (0:ℝ), ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d₀ > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ d, 0 < d → d ≤ d₀ → ∃ D > (0:ℝ), ∀ N : ℕ, ∃ S > (0:ℝ),
    ∀ {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B] {s n : ℕ}
      {K : Channel (width m) B} {c : Law B} {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ}
      {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {δ η : ℝ}
      {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E} {𝒱 : ℕ → Set (Ω → B → ℝ)}
      (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ →
      2*((width m:ℝ)^3*H*η) ≤ 1 → (∀ a t : ℕ, a+t < n+1 → ∀ i ≥ 4, Tree.Visits ν (q a).toMeasure id
        (power (Terminal.rule h.interior) t) i δ) →
      ∀ {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}, (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν (Λ (i+1) x)
        (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      ∀ {a : ℕ} {z : ∀ r, Word B r → ℝ} {d' τ e : ℝ}, 2*d ≤ d' → 0 < e →
      Admissible β (q a) ((N+1)*(2*(2*k))) d' τ z →
      (width m:ℝ)^(3*(n+1))*(S*(τ*(2*τ/e)^N)) ≤ e*ρ^(n+1) →
      ∃ b : ℕ → E, ∀ j, a ≤ j → j ≤ n+1 →
        (∃ w, Decays (q j) (2*k) d (D*(e*ρ^(j-a))) w ∧
          summed (q j) w = h.run Λ a (summed (q a) z) b j) ∧
        (j < n+1 → ‖b j‖ ≤ D*(e*ρ^(j-a))) := by
  obtain ⟨δ,hδ,h⟩ := Stage.input_uniform (E := E) hν hH hp
  exact ⟨δ,hδ,h hm hC⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
