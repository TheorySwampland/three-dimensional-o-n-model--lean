module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Single
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Represent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Decay of a whole input. Finitely many bounded layers go through the
spin chain; a small rest is only transported, at the price of the volume
of the covered block. -/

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

/-- Finitely many starts are added. -/
theorem Stage.assemble {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : ProbabilityMeasure Ω} {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty B] {m s n : ℕ} {K : Channel (width m) B} {c : Law B} {β : Group3 →* Equiv.Perm B}
    {ℓ : ℕ → ℕ} {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {κ δ C η : ℝ}
    {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E} {𝒱 : ℕ → Set (Ω → B → ℝ)}
    (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱) {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)} {a k R : ℕ}
    (hk : 1 ≤ k) {d : ℝ} (hd : 0 < d) {G : ℕ → Hilbert (q a)} {X Y : ℕ → ℕ → ℝ}
    (hG : ∀ r ∈ range R, ∃ b : ℕ → E, ∀ j, a ≤ j → j ≤ n+1 →
      (∃ w, Decays (q j) (2*k) d (X r j) w ∧ summed (q j) w = h.run Λ a (G r) b j) ∧
      (j < n+1 → ‖b j‖ ≤ Y r j)) :
    ∃ b : ℕ → E, ∀ j, a ≤ j → j ≤ n+1 →
      (∃ w, Decays (q j) (2*k) d (∑ r ∈ range R, X r j) w ∧
        summed (q j) w = h.run Λ a (∑ r ∈ range R, G r) b j) ∧
      (j < n+1 → ‖b j‖ ≤ ∑ r ∈ range R, Y r j) := by
  choose! b hb using hG
  refine ⟨fun j => ∑ r ∈ range R, b r j,fun j haj hj => ⟨?_,fun hj' => ?_⟩⟩
  · have h₁ : ∀ r ∈ range R, ∃ w, Decays (q j) (2*k) d (X r j) w ∧
        summed (q j) w = h.run Λ a (G r) (b r) j := fun r hr => (hb r hr j haj hj).1
    choose! w hw using h₁
    refine ⟨∑ r ∈ range R, w r,Decays.sum (fun r hr => (hw r hr).1) (by omega),?_⟩
    rw [summed_sum (fun r hr => (hw r hr).1) hd hk,h.run_sum (range R) G b haj]
    exact sum_congr rfl fun r hr => (hw r hr).2
  · exact (norm_sum_le _ _).trans (sum_le_sum fun r hr => (hb r hr j haj hj).2 hj')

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

theorem Stage.full_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ {m : ℕ}, 1 ≤ m → ∀ {C : ℝ}, 0 < C →
    ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d₀ > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ d, 0 < d → d ≤ d₀ → ∃ D > (0:ℝ), ∀ {B : Type} [Fintype B]
      [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B] {s n : ℕ} {K : Channel (width m) B}
      {c : Law B} {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ}
      {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {δ η : ℝ}
      {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E} {𝒱 : ℕ → Set (Ω → B → ℝ)}
      (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ →
      2*((width m:ℝ)^3*H*η) ≤ 1 → (∀ a t : ℕ, a+t < n+1 → ∀ i ≥ 4, Tree.Visits ν (q a).toMeasure id
        (power (Terminal.rule h.interior) t) i δ) →
      ∀ {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}, (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν (Λ (i+1) x)
        (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      ∀ {a R : ℕ} {f : ∀ r, Word B r → ℝ} {g : ∀ r, Word B r → ℝ} {e T : ℝ}, 0 < e →
      (∀ r < R, ∀ y, |f r y| ≤ e*exp (-(2*d*r))) →
      (∀ r < R, ∀ v y, f r (carryWord β v r y) = f r y) →
      (∀ r < R, ∫ w, f r ((box r).restrict w) ∂(q a).toMeasure = 0) → Decays (q a) (2*(2*k)) d T g →
      ∃ b : ℕ → E, ∀ j, a ≤ j → j ≤ n+1 →
        (∃ w, Decays (q j) (2*k) d (D*(e*ρ^(j-a)+(width m:ℝ)^(3*(j-a))*T)) w ∧
          summed (q j) w = h.run Λ a (∑ r ∈ range R, (Hilbert.tests (q a)).expand (box r) (f r)+
            summed (q a) g) b j) ∧ (j < n+1 → ‖b j‖ ≤ D*(e*ρ^(j-a))) := by
  obtain ⟨δ₁,hδ₁,hsingle⟩ := Stage.single_uniform (E := E) hν hH hp
  obtain ⟨η₁,hη₁,htransport⟩ := transport hν
  refine ⟨min δ₁ η₁,lt_min hδ₁ hη₁,fun {m} hm {C} hC k hk κ hκ => ?_⟩
  obtain ⟨d₁,hd₁,D₁,hD₁,ρ,hρ,A,hsingle⟩ := hsingle hm hC k hk κ hκ
  obtain ⟨c₁,hc₁,C₁,hC₁,htransport⟩ := htransport k hk
  refine ⟨min d₁ c₁,lt_min hd₁ hc₁,ρ,hρ,fun d hd hd₀ => ?_⟩
  obtain ⟨S,hS,hsum⟩ := finite_price A hd
  let D := D₁*S+C₁+1
  have hD : 0 < D := by positivity
  refine ⟨D,hD,?_⟩
  intro B _ _ _ _ s n K c β ℓ P q δ η low coef 𝒱 h hδ hη hvis Λ hΛ a R f g e T he hf hinv hz hg
  have hT : 0 ≤ T := hg.nonneg
  have hW : (3:ℝ) ≤ width m := by
    have : 3 ≤ width m := by unfold width; omega
    exact Nat.ofNat_le_cast.mpr this
  let G (r : ℕ) : Hilbert (q a) :=
    if r < R then (Hilbert.tests (q a)).expand (box r) (f r) else summed (q a) g
  let X (r j : ℕ) : ℝ := if r < R then D₁*(1+r)^A*exp (d*r)*(e*exp (-(2*d*r)))*ρ^(j-a) else
    (C₁+1)*((width m:ℝ)^(3*(j-a))*T)
  let Y (r j : ℕ) : ℝ := if r < R then D₁*(1+r)^A*exp (d*r)*(e*exp (-(2*d*r)))*ρ^(j-a) else 0
  have hall : ∀ r ∈ range (R+1), ∃ b : ℕ → E, ∀ j, a ≤ j → j ≤ n+1 →
      (∃ w, Decays (q j) (2*k) d (X r j) w ∧ summed (q j) w = h.run Λ a (G r) b j) ∧
      (j < n+1 → ‖b j‖ ≤ Y r j) := by
    intro r _
    by_cases hr : r < R
    · simp only [X,Y,G,ite_eq_left hr]
      exact hsingle h (hδ.trans (min_le_left _ _)) hη hvis hΛ hd (hd₀.trans (min_le_left _ _))
        (by positivity) (hf r hr) (hinv r hr) (hz r hr)
    · simp only [X,Y,G,ite_eq_right hr]
      refine ⟨fun _ => 0,fun j haj hj => ⟨?_,fun _ => by rw [norm_zero]⟩⟩
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le haj
      rw [Nat.add_sub_cancel_left]
      cases l with
      | zero =>
        refine ⟨g,hg.mono (by omega) le_rfl ?_,(h.run_start a _ _).symm⟩
        rw [Nat.mul_zero,pow_zero,one_mul]
        exact le_mul_of_one_le_left hT (by linarith only [hC₁])
      | succ t =>
        obtain ⟨w,hw,hw'⟩ := htransport (q := fun i => q (a+i)) (t := t) h.interior
          (fun i => h.homogeneous (a+i)) (fun i => (h.reported (a+i)).entries_pos)
          (fun i hi => h.push (a+i) (by omega)) (hδ.trans (min_le_right _ _))
          (hvis a t (by omega)) hd hg
        refine ⟨w,hw.mono le_rfl ?_ ?_,?_⟩
        · refine le_min (hd₀.trans (min_le_right _ _)) ?_
          have h₁ : (2:ℝ) ≤ (width m:ℝ)^(t+1) := by
            have := one_le_pow₀ (n := t) (show (1:ℝ) ≤ width m by linarith only [hW])
            rw [pow_succ]
            nlinarith only [this,hW]
          have h₂ := mul_le_mul_of_nonneg_left h₁ hd.le
          linarith only [h₂]
        · rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith only []) (by positivity)
        · rw [hw']
          exact (h.run_tower (Λ := Λ) (a := a) (k := t+1) hj (summed (q a) g) fun _ _ => rfl).symm
  obtain ⟨b,hb⟩ := h.assemble (Λ := Λ) hk hd hall
  have hGsum : ∑ r ∈ range (R+1), G r =
      ∑ r ∈ range R, (Hilbert.tests (q a)).expand (box r) (f r)+summed (q a) g := by
    rw [sum_range_succ]
    refine congrArg₂ (· + ·) (sum_congr rfl fun r hr => ite_eq_left (mem_range.mp hr))
      (ite_eq_right (lt_irrefl R))
  have hfinite (j : ℕ) : ∑ r ∈ range R, D₁*(1+(r:ℝ))^A*exp (d*r)*(e*exp (-(2*d*r)))*ρ^(j-a) ≤
      D₁*S*(e*ρ^(j-a)) := by
    have h₁ (r : ℕ) : D₁*(1+(r:ℝ))^A*exp (d*r)*(e*exp (-(2*d*r)))*ρ^(j-a) =
        D₁*(e*ρ^(j-a))*((1+(r:ℝ))^A*exp (-(d*r))) := by
      rw [show -(d*(r:ℝ)) = d*r+-(2*d*r) by ring,Real.exp_add]
      ring
    simp only [h₁,← mul_sum]
    have := pow_nonneg hρ.1.le (j-a)
    calc
      _ ≤ D₁*(e*ρ^(j-a))*S := mul_le_mul_of_nonneg_left (hsum R) (by positivity)
      _ = _ := by ring
  refine ⟨b,fun j haj hj => ?_⟩
  obtain ⟨⟨w,hw,hw'⟩,hb'⟩ := hb j haj hj
  rw [hGsum] at hw'
  have hρj := pow_nonneg hρ.1.le (j-a)
  have hWj : 0 ≤ (width m:ℝ)^(3*(j-a))*T := by positivity
  refine ⟨⟨w,hw.mono le_rfl le_rfl ?_,hw'⟩,fun hj' => (hb' hj').trans ?_⟩
  · rw [sum_range_succ]
    have h₁ : ∑ r ∈ range R, X r j = ∑ r ∈ range R,
        D₁*(1+(r:ℝ))^A*exp (d*r)*(e*exp (-(2*d*r)))*ρ^(j-a) :=
      sum_congr rfl fun r hr => ite_eq_left (mem_range.mp hr)
    have h₂ : X R j = (C₁+1)*((width m:ℝ)^(3*(j-a))*T) := ite_eq_right (lt_irrefl R)
    rw [h₁,h₂]
    refine (add_le_add (hfinite j) le_rfl).trans ?_
    unfold D
    have h₃ : 0 ≤ (C₁+1)*(e*ρ^(j-a)) := by positivity
    have h₄ : 0 ≤ D₁*S*((width m:ℝ)^(3*(j-a))*T) := by positivity
    linarith only [h₃,h₄]
  · rw [sum_range_succ]
    have h₁ : ∑ r ∈ range R, Y r j = ∑ r ∈ range R,
        D₁*(1+(r:ℝ))^A*exp (d*r)*(e*exp (-(2*d*r)))*ρ^(j-a) :=
      sum_congr rfl fun r hr => ite_eq_left (mem_range.mp hr)
    have h₂ : Y R j = 0 := ite_eq_right (lt_irrefl R)
    rw [h₁,h₂,add_zero]
    refine (hfinite j).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    unfold D
    linarith only [hC₁]

theorem Stage.full {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {H : ℝ} (hH : 0 < H) (hp : Pin H) {m : ℕ} (hm : 1 ≤ m)
    {C : ℝ} (hC : 0 < C) : ∃ δ₀ > (0:ℝ), ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d₀ > (0:ℝ),
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ d, 0 < d → d ≤ d₀ → ∃ D > (0:ℝ), ∀ {B : Type} [Fintype B]
      [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B] {s n : ℕ} {K : Channel (width m) B}
      {c : Law B} {β : Group3 →* Equiv.Perm B} {ℓ : ℕ → ℕ}
      {P : ∀ i, Recovery.Letter.Sensor B 0 (ℓ i)} {q : ℕ → Letters B} {δ η : ℝ}
      {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E} {𝒱 : ℕ → Set (Ω → B → ℝ)}
      (h : Stage ν m s n K c β ℓ P q κ δ C η low coef 𝒱), δ ≤ δ₀ →
      2*((width m:ℝ)^3*H*η) ≤ 1 → (∀ a t : ℕ, a+t < n+1 → ∀ i ≥ 4, Tree.Visits ν (q a).toMeasure id
        (power (Terminal.rule h.interior) t) i δ) →
      ∀ {Λ : ∀ i, E →ₗ[ℝ] Hilbert (q i)}, (∀ i < n, ∀ x, Reads (reader (P (i+1))) ν (Λ (i+1) x)
        (spread (grid (width (ℓ i)) m) (low i x)) fun _ _ => 0) →
      ∀ {a R : ℕ} {f : ∀ r, Word B r → ℝ} {g : ∀ r, Word B r → ℝ} {e T : ℝ}, 0 < e →
      (∀ r < R, ∀ y, |f r y| ≤ e*exp (-(2*d*r))) →
      (∀ r < R, ∀ v y, f r (carryWord β v r y) = f r y) →
      (∀ r < R, ∫ w, f r ((box r).restrict w) ∂(q a).toMeasure = 0) → Decays (q a) (2*(2*k)) d T g →
      ∃ b : ℕ → E, ∀ j, a ≤ j → j ≤ n+1 →
        (∃ w, Decays (q j) (2*k) d (D*(e*ρ^(j-a)+(width m:ℝ)^(3*(j-a))*T)) w ∧
          summed (q j) w = h.run Λ a (∑ r ∈ range R, (Hilbert.tests (q a)).expand (box r) (f r)+
            summed (q a) g) b j) ∧ (j < n+1 → ‖b j‖ ≤ D*(e*ρ^(j-a))) := by
  obtain ⟨δ,hδ,h⟩ := Stage.full_uniform (E := E) hν hH hp
  exact ⟨δ,hδ,h hm hC⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
