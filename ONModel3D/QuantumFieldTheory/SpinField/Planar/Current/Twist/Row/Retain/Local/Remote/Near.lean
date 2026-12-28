module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Remote.Tide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Settle
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Near

/-! A bounded inflow and a local terminal window. The two
estimates for separated tuples may have different endpoint prices,
so the common bound retains their sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open Bridge.Chain.Marks (lag measurable_lag)
open Height.Wave (Space)
open Long.Cone.State (Window)
open Long.Cone.Calm (Chosen exists_tuned size_measurable)
open Qualification (amplitude amplitude_pos)
open Long.Cone.Order hiding medium media active source
open Arrival
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A η : ℝ}
  {v : ℕ → ℕ} {S : ℕ → Arrival} {𝒰 : Filter ℕ}

theorem settle (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) {l : List (Space → ℝ)} {φ : Space → ℝ} (hl : Windows l ρ)
    (hφ : Window φ ρ) {B₀ ε : ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 < ε) : ∃ (C : ℝ) (v₀ : ℕ), 0 ≤ C ∧
      ∀ (S : Arrival) (v : ℕ) (h : Fit ν p A M S v), v₀ ≤ v → ∀ σ τ : S.I → ℝ≥0∞,
        (∀ y, τ y ≤ ENNReal.ofReal B₀ * onPanel S v y) →
        ∀ B : (S.I → ℝ) → Set S.I, Seen B → (∀ r, ∀ x ∈ B r, x ∈ ball S v ρ) →
        part S.graph σ (l.map (medium hν v S h.ready.nonneg).mark : List (S.I → ℝ≥0∞))
          ((medium hν v S h.ready.nonneg).mark φ) τ B S.q ≤
          ENNReal.ofReal ε * inflow S v σ + ENNReal.ofReal C * Long.Cone.Order.mass S.graph σ
            (l.map (medium hν v S h.ready.nonneg).mark : List (S.I → ℝ≥0∞))
              (fun u r => (medium hν v S h.ready.nonneg).size (B r) * leg S.graph τ u r) S.q := by
  obtain ⟨β,hβ,hcell⟩ := tide_cell (p := p) (A := A) hν hp hp' hM hρ hA
  obtain ⟨γ,hγ,hγ',hshed⟩ := shed_mean (p := p) (A := A) hν hp hp' hM hρ hA
  obtain ⟨T,m,α,κ,ht⟩ := exists_tuned hβ hγ hγ'
  obtain ⟨D,C,e,hD,hC,he,hT⟩ := priced_local hν hp hp' (m+2) ht.odd
  obtain ⟨D',C',hD',hC',hT'⟩ := paired_local hν (m+2) ht.odd
  obtain ⟨K₁,hK₁,hk₁⟩ := tide_leg (p := p) (A := A) hν hp hp' hM hρ hA hl
  obtain ⟨K₂,hK₂,hk₂⟩ := hcell l hl m
  obtain ⟨K₃,hK₃,hk₃⟩ := hshed l hl
  obtain ⟨K₄,hK₄,hk₄⟩ := tide_lag (p := p) (A := A) hν hp hp' hM hρ hA hl hφ
  let K := (1+e)*32^3+K₁+K₂+K₃+K₄
  obtain ⟨C₁,v₀,hC₁,hc⟩ := settle_end (p := p) (A := A) (M := M) hν hp hp' hM hρ hA hγ hγ' ht hD hC hD' hC' 0
    hl hφ (B₀ := B₀*K) (by positivity) hε
  refine ⟨C₁,max v₀ (2*(l.length+(m+1))),hC₁,?_⟩
  intro S v h hv₀ σ τ hτ B hB hball
  obtain ⟨hv,hlen⟩ := max_le_iff.mp hv₀
  have hmv : m+2 ≤ v := by omega
  refine hc S v h hv σ τ _ (S.panel v) ?_ B hB hball
    fun r x hx => ball_panel hρ S v (hball r x hx)
  have hq := h.ready.nonneg
  have hN : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have hb := amplitude_pos hν (2^v)
  have hlm := measurable_lag ((medium hν v S hq).mark φ) S.q
  have hend {x : ℝ≥0∞} {a a' : ℝ} (ha : a ≤ a'*K) (hx : x ≤ ENNReal.ofReal B₀ *
      (ENNReal.ofReal a * inflow S v σ)) : x ≤ ENNReal.ofReal (B₀*(a'*K)) * inflow S v σ := by
    rw [← mul_assoc,← ENNReal.ofReal_mul hB₀] at hx
    exact hx.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha hB₀)) le_rfl)
  have hpanel (b : S.I) (hb : τ b ≠ 0) : b ∈ S.panel v := by
    by_contra hn
    have h := hτ b
    rw [onPanel,ite_eq_right hn,mul_zero] at h
    exact hb (nonpos_iff_eq_zero.mp h)
  have hsum (t : ℕ) (x : ℝ) (hx : 0 ≤ x) (hxe : x ≤ 1+e) :
      (∑ b, τ b * ENNReal.ofReal x) * inflow S v σ ≤
        ENNReal.ofReal (B₀*K * (((2:ℝ)^t)^12 * ((2:ℝ)^v)^3)) * inflow S v σ := by
    have hX : (1:ℝ) ≤ ((2:ℝ)^t)^12 := one_le_pow₀ (one_le_pow₀ one_le_two)
    have htot : ∑ b, τ b ≤ ENNReal.ofReal B₀ * ENNReal.ofReal (32^3*((2:ℝ)^v)^3) := by
      rw [← panel_total h.ready hM,Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => hτ y
    rw [← Finset.sum_mul]
    refine mul_le_mul' ((mul_le_mul' htot le_rfl).trans ?_) le_rfl
    rw [← ENNReal.ofReal_mul hB₀,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : ((2:ℝ)^v)^3 ≤ ((2:ℝ)^t)^12 * ((2:ℝ)^v)^3 := le_mul_of_one_le_left hN.le hX
    have h₂ : x*32^3 ≤ K := by
      refine (mul_le_mul_of_nonneg_right hxe (by norm_num : (0:ℝ) ≤ 32^3)).trans ?_
      simp only [K]
      linarith
    calc B₀*(32^3*((2:ℝ)^v)^3)*x = B₀*(x*32^3)*((2:ℝ)^v)^3 := by ring
      _ ≤ _ := by gcongr
  refine ⟨fun j t s hjt h4 hs _ => ⟨fun _ => e,fun _ => he.le,fun b hb => ?_,
      hsum t e he.le (le_add_of_nonneg_left zero_le_one)⟩,
    fun s hs _ => ⟨fun _ => 1,fun _ => zero_le_one,
      fun b hb => hT' h.indexed h.ready.upper h.compare hmv b (hpanel b hb) _,
      hsum v 1 zero_le_one (le_add_of_nonneg_right he.le)⟩,?_,?_,fun i u hiu => ?_,
      fun i u hiu hu hin => ?_⟩
  · refine hT h.indexed h.ready.upper h.compare hmv b (hpanel b hb) _ j ?_
    rw [show 4 = 2^2 by norm_num,← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · have := hend (a := K₁) (a' := 1) (by simp only [K]; linarith) ((load_scale S.graph (σ := σ) hq hτ).trans
      (mul_le_mul' le_rfl (hk₁ S v h (by omega) σ)))
    rwa [one_mul] at this
  · have := hend (a := K₄) (a' := 1) (by simp only [K]; linarith) ((Long.Cone.Calm.final_end S.graph (σ := σ) hq
      (hlm.mul hlm) hτ).trans (mul_le_mul' le_rfl (hk₄ S v h (by omega) σ)))
    rwa [one_mul] at this
  · have := hend (a' := (((2:ℝ)^v)^3 * amplitude ν (2^v))^(m+2) * ((2:ℝ)^u)^(-β)) (by
      have h₁ : K₂ ≤ K := by simp only [K]; linarith
      have h₂ : 0 ≤ (((2:ℝ)^v)^3 * amplitude ν (2^v))^(m+2) * ((2:ℝ)^u)^(-β) := by positivity
      calc _ = (((2:ℝ)^v)^3 * amplitude ν (2^v))^(m+2) * ((2:ℝ)^u)^(-β) * K₂ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₁ h₂) ((Long.Cone.Calm.final_end S.graph (σ := σ) hq
      (measurable_crossing S _ _ _ _ _ _) hτ).trans (mul_le_mul' le_rfl
        (hk₂ S v i u h hlen hiu σ).2))
    refine this.trans_eq (congrArg (ENNReal.ofReal · * _) (by ring))
  · have hm : ∀ w, Measurable fun r => (medium hν v S hq).size (shed S v i ρ r) *
        leg S.graph (onPanel S v) w r :=
      fun w => (size_measurable (medium hν v S hq) (shed_seen S v i ρ)).mul (measurable_leg S.graph _ w)
    have h₁ : Long.Cone.Order.mass S.graph σ (l.map (medium hν v S hq).mark : List (S.I → ℝ≥0∞))
        (fun u r => (medium hν v S hq).size (shed S v i ρ r) * leg S.graph τ u r) S.q ≤
        ENNReal.ofReal B₀ * Long.Cone.Order.mass S.graph σ (l.map (medium hν v S hq).mark : List (S.I → ℝ≥0∞))
          (fun u r => (medium hν v S hq).size (shed S v i ρ r) * leg S.graph (onPanel S v) u r) S.q := by
      rw [← mass_scale S.graph hm]
      refine mass_mono S.graph hq fun w r _ _ => ?_
      rw [mul_left_comm]
      refine mul_le_mul' le_rfl ?_
      rw [leg,leg,Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => (mul_le_mul' (hτ y) le_rfl).trans_eq (mul_assoc ..)
    have := hend (a' := ((2:ℝ)^u)^(-γ)) (by
      have h₁ : K₃ ≤ K := by simp only [K]; linarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h₁ (by positivity)) (h₁.trans (mul_le_mul' le_rfl
        (hk₃ S v i u h (by omega) hiu hu hin σ)))
    refine this.trans_eq (congrArg (ENNReal.ofReal · * _) (by ring))

/-- The estimate for chosen sets, for a bounded inflow and a local terminal window. -/
theorem chosen_local_of_fit (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p)
    (hp' : p < 3) (hA : 0 ≤ A) (hj : Harmonic.Limit.Joint ν η atTop v) (hu : 𝒰 ≤ atTop)
    (hM : 16 ≤ M) (hρ : ρ < 16) (hS : ∀ i, (S i).Ready M (v i))
    (hfit : ∀ᶠ i in 𝒰, Fit ν p A M (S i) (v i))
    {σ : ∀ i, (media hν v S (fun i => (hS i).nonneg) i).I → ℝ≥0∞} {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (hσ : ∀ᶠ i in 𝒰, inflow (S i) (v i) (σ i) ≤ D) {f : Space → ℝ} (hf : Window f ρ) :
    Chosen 𝒰 (media hν v S fun i => (hS i).nonneg) ρ σ
      fun i => (media hν v S (fun i => (hS i).nonneg) i).raw f := by
  intro l φ hl hφ ε hε
  obtain ⟨B,hB,hb⟩ := Long.Cone.Order.Window.bounded hf
  let ε₀ := min ε 1
  have hε₀ : ε₀ ≠ 0 := (lt_min (pos_iff_ne_zero.mpr hε) one_pos).ne'
  have hε₁ : ε₀/2 ≠ 0 := (ENNReal.half_pos hε₀).ne'
  have hε₂ : ε₀/2 ≠ ⊤ := (ENNReal.div_lt_top (min_lt_of_right_lt ENNReal.one_lt_top).ne two_ne_zero).ne
  let e := ε₀/2/(D+1)
  have he : e ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε₁,by simp [hD]⟩
  have he' : e ≠ ⊤ := (ENNReal.div_lt_top hε₂ (by simp)).ne
  obtain ⟨C,v₀,hC,hc⟩ := settle (p := p) (A := A) (B₀ := B) hν hp hp' hM hρ hA hl hφ hB.le
    (ENNReal.toReal_pos he he')
  let δ := ε₀/2/(ENNReal.ofReal C+1)
  refine ⟨δ,ENNReal.div_ne_zero.mpr ⟨hε₁,by simp⟩,?_⟩
  filter_upwards [hfit,hu (hj.grows.eventually (eventually_ge_atTop v₀)),hσ]
    with i hfit h₃ h₄ B' hB' hball hm
  have h := hc (S i) (v i) hfit h₃ (σ i) ((media hν v S (fun i => (hS i).nonneg) i).raw f)
    (Arrival.raw_panel (S := S i) (v := v i) hρ hf hb) B' hB' fun r y hy => mem_ball.mpr (hball r y hy)
  refine h.trans ?_
  rw [ENNReal.ofReal_toReal he']
  have hc₁ {a b : ℝ≥0∞} (hb : b ≠ ⊤) : a/(b+1)*b ≤ a :=
    (mul_le_mul' le_rfl le_self_add).trans (ENNReal.div_mul_cancel (by simp) (by simp [hb])).le
  calc _ ≤ e*D + ENNReal.ofReal C*δ := add_le_add (mul_le_mul' le_rfl h₄) (mul_le_mul' le_rfl hm)
    _ ≤ ε₀/2 + ε₀/2 := by
      refine add_le_add (hc₁ hD) ?_
      rw [mul_comm]
      exact hc₁ ENNReal.ofReal_ne_top
    _ = ε₀ := ENNReal.add_halves _
    _ ≤ ε := min_le_left _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
