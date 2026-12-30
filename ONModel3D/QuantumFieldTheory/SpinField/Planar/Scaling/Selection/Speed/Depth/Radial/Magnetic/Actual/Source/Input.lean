module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Series
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! High moment input theorem. The linear cost and exponential lag
rate do not depend on the number of levels of the window. -/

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

/-- A polynomial times an exponential has a finite sum. -/
private theorem finite_price (A : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ S > (0:ℝ), ∀ R : ℕ, ∑ r ∈ range R, (1+(r:ℝ))^A*exp (-(d*r)) ≤ S := by
  have h₁ : Summable fun r : ℕ => (r:ℝ)^A*exp (-d)^r :=
    summable_pow_mul_geometric_of_norm_lt_one A (by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
  have h₂ : Summable fun r : ℕ => (1+(r:ℝ))^A*exp (-(d*r)) := by
    refine (((summable_nat_add_iff 1).mpr h₁).mul_left (exp d)).congr fun r => ?_
    push_cast
    rw [pow_succ (exp (-d)),← Real.exp_natCast_mul,show (r:ℝ)+1 = 1+r by ring]
    have h₃ : exp d*exp (-d) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    calc
      _ = (1+(r:ℝ))^A*exp (r*-d)*(exp d*exp (-d)) := by ring
      _ = _ := by rw [h₃,mul_one,show (r:ℝ)*-d = -(d*r) by ring]
  have h₄ (r : ℕ) : 0 ≤ (1+(r:ℝ))^A*exp (-(d*r)) := by positivity
  exact ⟨∑' r : ℕ, (1+(r:ℝ))^A*exp (-(d*r))+1,add_pos_of_nonneg_of_pos (tsum_nonneg h₄) one_pos,
    fun R => (h₂.sum_le_tsum _ fun r _ => h₄ r).trans (le_add_of_nonneg_right zero_le_one)⟩

theorem input {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ {m : ℕ}, 1 ≤ m → ∀ {C L : ℝ}, 0 < C → 0 < L →
    ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d₀ > (0:ℝ), ∃ ρ ∈ Set.Ioo (0:ℝ) 1,
    ∃ N : ℕ, ∀ d, 0 < d → d ≤ d₀ → ∃ D > (0:ℝ), ∀ {B : Type} [Fintype B] [MeasurableSpace B]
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
      ∀ {a : ℕ} {z : ∀ r, Word B r → ℝ} {d' τ : ℝ}, 2*d ≤ d' → 0 < τ →
      Admissible β (q a) ((N+1)*(2*(2*k))) d' τ z →
      let b := removed m n P U π a z
      ∀ j, a ≤ j → j ≤ n+1 →
        Bound (q j) k d (D*(τ*ρ^(j-a))) (h.run Λ a (summed (q a) z) b j) ∧
        (j < n+1 → ‖b j‖ ≤ D*(τ*ρ^(j-a))) := by
  obtain ⟨δ₁,hδ₁,hmain⟩ := single (E := E) hν hH hp
  obtain ⟨δ₂,hδ₂,hpass⟩ := budget (E := E) hν hH hp
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun {m} hm {C L} hC hL k hk κ hκ => ?_⟩
  obtain ⟨d₁,hd₁,D₁,hD₁,ρ,hρ,A,N,hmain⟩ := hmain hm hC hL k hk κ hκ
  obtain ⟨d₂,hd₂,S,hS,D,hD,hpass⟩ := hpass hm hC k hk κ hκ
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,ρ,hρ,N,fun d hd hd₀ => ?_⟩
  obtain ⟨T,hT,hsum⟩ := finite_price A hd
  refine ⟨D₁*T+S,by positivity,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η U π 𝒱 h hδ hη hvis Λ hΛ₀ hΛ hU hflat hc a z d' τ hd' hτ
    hz b j haj hj
  have hz' := hz.decays.mono le_rfl hd' le_rfl
  let Z (r : ℕ) := (Hilbert.tests (q a)).expand (box r) (z r)
  let V (r : ℕ) := D₁*(1+(r:ℝ))^A*exp (d*r)*(τ*exp (-(2*d*r)))*ρ^(j-a)
  have hpiece (r : ℕ) :
      Bound (q j) k d (V r) (h.run Λ a (Z r) (piece m P U π a z r) j) ∧
      (j < n+1 → ‖piece m P U π a z r j‖ ≤ V r) := by
    obtain ⟨hr,hr'⟩ := delay_spec hm r
    have h₁ : layer_size (q a) ((N+1)*(2*(2*k))) z r ≤ τ*exp (-(2*d*r)) := by
      have h₂ := mul_le_mul_of_nonneg_right (layer_bound hz' r) (Real.exp_pos (-(2*d*r))).le
      rwa [mul_right_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at h₂
    exact hmain h (hδ.trans (min_le_left _ _)) hη hvis hΛ₀ hΛ hU hflat hc hd
      (hd₀.trans (min_le_left _ _)) hr hr' (by positivity) h₁ (hz.carry r) (hz.mean r) j haj hj
  have hρj := pow_pos hρ.1 (j-a)
  have hfinite (R : ℕ) : ∑ r ∈ range R, V r ≤ D₁*T*(τ*ρ^(j-a)) := by
    have h₁ (r : ℕ) : V r = D₁*(τ*ρ^(j-a))*((1+(r:ℝ))^A*exp (-(d*r))) := by
      unfold V
      rw [show -(d*(r:ℝ)) = d*r+-(2*d*r) by ring,Real.exp_add]
      ring
    simp only [h₁,← mul_sum]
    calc
      _ ≤ D₁*(τ*ρ^(j-a))*T := mul_le_mul_of_nonneg_left (hsum R) (by positivity)
      _ = _ := by ring
  refine ⟨?_,fun hj' => ?_⟩
  · have h₁ : Filter.Tendsto (fun R : ℕ => (width m:ℝ)^(3*(j-a))*(exp (-(d*R))*τ)) Filter.atTop
        (nhds ((width m:ℝ)^(3*(j-a))*(0*τ))) := by
      refine (Filter.Tendsto.mul_const τ ?_).const_mul _
      refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
      exact tendsto_natCast_atTop_atTop.const_mul_atTop hd
    rw [zero_mul,mul_zero] at h₁
    obtain ⟨R,hR,hR'⟩ := ((Filter.eventually_ge_atTop (radius m n)).and
      (h₁.eventually (ge_mem_nhds (mul_pos hτ hρj)))).exists
    obtain ⟨X,hX,he⟩ := split (k := 2*k) (by omega) hd
      (hz'.mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos N)) le_rfl le_rfl) R
    have hb := hpass h (hδ.trans (min_le_right _ _)) hη hvis hΛ₀ hΛ hU hflat d hd
      (hd₀.trans (min_le_right _ _))
    have h₂ := Bound.sum hk hd (S := range R) (fun r _ => (hpiece r).1)
    rw [run_split h hR haj hj he]
    refine (h₂.add (hb.pass haj hj hX) hk hd).mono le_rfl le_rfl ?_
    rw [add_mul]
    exact add_le_add (hfinite R) (mul_le_mul_of_nonneg_left hR' hS.le)
  · refine (norm_sum_le _ _).trans ((sum_le_sum fun r _ => (hpiece r).2 hj').trans ?_)
    exact (hfinite _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hS.le)
      (mul_pos hτ hρj).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source
