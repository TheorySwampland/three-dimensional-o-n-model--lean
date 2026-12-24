module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Shed

/-! The layers below the first one. A layer consists of the sites which are sound at one scale and
not at the next larger one, and the lowest set of the sites which are sound at no scale. Each of
them costs a negative power of the ratio of its scale to the record scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks Bridge.Chain.Adaptive
open Budget (dyadicLog IsRecord)
open Height.Wave (Space)
open State (Window Arrival place)
open Relative (Pristine)
open Qualification (amplitude amplitude_pos)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A : ℝ}

/-- An arrival state at a record scale. -/
structure Fit (ν : ProbabilityMeasure (SpinConfiguration 2)) (p A : ℝ) (M : ℕ) (S : Arrival) (v : ℕ) :
    Prop where
  ready : S.Ready M v
  pristine : Pristine ν S.q (S.panel v)
  record : Record ν p A v
  three : 3 ≤ v
  top : IsRecord (dyadicLog (boxSum ν)) (5/6) v

/-- The least number of sites with relative volume x at the scale 2^v. -/
def quota (v : ℕ) (x : ℝ) : ℕ := ⌈x*((2:ℝ)^v)^3⌉₊

theorem quota_spec {v : ℕ} {x : ℝ} (hx : 1 ≤ x*((2:ℝ)^v)^3) : 1 ≤ quota v x ∧
    (quota v x:ℝ)/((2:ℝ)^v)^3 ≤ 2*x ∧ ((2:ℝ)^v)^3/(quota v x:ℝ) ≤ x⁻¹ := by
  have hN : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have hx₀ : 0 < x := by
    by_contra hc
    push Not at hc
    linarith [mul_nonpos_of_nonpos_of_nonneg hc hN.le]
  have h₁ := Nat.le_ceil (x*((2:ℝ)^v)^3)
  have h₂ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ x*((2:ℝ)^v)^3)).le
  have h₃ : (1:ℝ) ≤ quota v x := hx.trans h₁
  refine ⟨by exact_mod_cast h₃,?_,?_⟩
  · rw [div_le_iff₀ hN]
    change (⌈x*((2:ℝ)^v)^3⌉₊:ℝ) ≤ _
    linarith
  · rw [div_le_iff₀ (by linarith),inv_mul_eq_div,le_div_iff₀ hx₀,mul_comm]
    exact h₁

theorem quota_power {γ : ℝ} (hγ' : γ ≤ 1) {t v : ℕ} (ht : t ≤ v) :
    1 ≤ ((2:ℝ)^t)^(-(γ/2)) * ((2:ℝ)^v)^3 := by
  have hU : (1:ℝ) ≤ 2^t := one_le_pow₀ one_le_two
  have hp : (0:ℝ) < 2^t := by positivity
  rw [Real.rpow_neg hp.le,inv_mul_eq_div,one_le_div (by positivity)]
  calc ((2:ℝ)^t)^(γ/2) ≤ ((2:ℝ)^t)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hU (by linarith)
    _ = 2^t := Real.rpow_one _
    _ ≤ 2^v := pow_le_pow_right₀ one_le_two ht
    _ ≤ ((2:ℝ)^v)^3 := le_self_pow₀ (one_le_pow₀ one_le_two) (by norm_num)

theorem rate_anti {m t s : ℕ} {β β' ε c x : ℝ} (hε : 0 < ε) (h : β ≤ β') :
    rate m t s β' ε c x ≤ rate m t s β ε c x := by
  have : ((2:ℝ)^s)^(-β') ≤ ((2:ℝ)^s)^(-β) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (neg_le_neg h)
  unfold rate
  gcongr

theorem bed_anti {v m s : ℕ} {β β' ε c x : ℝ} (hε : 0 < ε) (h : β ≤ β') :
    bedRate ν v m s β' ε c x ≤ bedRate ν v m s β ε c x := by
  have : ((2:ℝ)^s)^(-β') ≤ ((2:ℝ)^s)^(-β) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (neg_le_neg h)
  unfold bedRate
  gcongr

/-- The event of many sites in a set without sound sites at the scale 2^i. -/
theorem crowd_shed (hν : IsFreeBoundaryState betaChi ν) {γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K)
    {S : Arrival} {v i u t : ℕ} (h : Fit ν p A M S v) (htu : t ≤ u + 1) (htv : t ≤ v) (hγ' : γ ≤ 1)
    {σ : ↥S.box → ℝ≥0∞} {L : List (↥S.box → ℝ≥0∞)}
    (hs : mass S.graph σ L (fun u r => (medium hν v S h.ready.intact.nonneg).size (shed S v i ρ r) *
      leg S.graph (Adaptive.onPanel S v) u r) S.q ≤ ENNReal.ofReal (K * ((2:ℝ)^u)^(-γ)) * inflow S v σ)
    {P : (↥S.box → ℝ) → Set ↥S.box} (hP : ∀ r, 0 ≤ r → r ≤ S.q → P r ⊆ shed S v i ρ r) :
    ENNReal.ofReal (((2:ℝ)^t)^(γ/4)) * mass S.graph σ L (fun u r =>
      crowd P (quota v (((2:ℝ)^t)^(-(γ/2)))) r * leg S.graph (Adaptive.onPanel S v) u r) S.q ≤
        ENNReal.ofReal (2*K * ((2:ℝ)^t)^(-(γ/4))) * inflow S v σ := by
  have hq := h.ready.intact.nonneg
  let N := medium hν v S hq
  have hT : (0:ℝ) < 2^t := by positivity
  have hT₁ : (1:ℝ) ≤ 2^t := one_le_pow₀ one_le_two
  obtain ⟨hn,-,hn'⟩ := quota_spec (quota_power hγ' htv)
  set n := quota v (((2:ℝ)^t)^(-(γ/2)))
  have e₁ : (((2:ℝ)^t)^(-(γ/2)))⁻¹ = ((2:ℝ)^t)^(γ/2) := by rw [← Real.rpow_neg hT.le,neg_neg]
  rw [e₁] at hn'
  have hm : ∀ w, Measurable fun r => N.size (shed S v i ρ r) * leg S.graph (Adaptive.onPanel S v) w r :=
    fun w => (size_measurable N (shed_seen S v i ρ)).mul (measurable_leg S.graph _ w)
  have h₁ : mass S.graph σ L (fun u r => crowd P n r * leg S.graph (Adaptive.onPanel S v) u r) S.q ≤
      ENNReal.ofReal (((2:ℝ)^t)^(γ/2)) * mass S.graph σ L (fun u r => N.size (shed S v i ρ r) *
        leg S.graph (Adaptive.onPanel S v) u r) S.q := by
    rw [← mass_scale S.graph hm]
    refine mass_mono S.graph hq fun w r hr hrq => ?_
    rw [← mul_assoc]
    refine mul_le_mul' ((crowd_size N P hn r).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hn')
      (size_mono N (hP r hr hrq)))) le_rfl
  refine (mul_le_mul' le_rfl (h₁.trans (mul_le_mul' le_rfl hs))).trans ?_
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have h₂ : ((2:ℝ)^u)^(-γ) ≤ 2 * ((2:ℝ)^t)^(-γ) := by
    have h₃ : (2:ℝ)^t/2 ≤ 2^u := by
      rw [div_le_iff₀ two_pos,← pow_succ]
      exact pow_le_pow_right₀ one_le_two htu
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h₃ (by linarith)).trans ?_
    rw [Real.div_rpow hT.le zero_le_two,div_eq_mul_inv,← Real.rpow_neg zero_le_two,neg_neg,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (2:ℝ)^γ ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hγ'
      _ = 2 := Real.rpow_one _
  calc _ ≤ ((2:ℝ)^t)^(γ/4) * ((2:ℝ)^t)^(γ/2) * (K * (2 * ((2:ℝ)^t)^(-γ))) := by gcongr
    _ = 2*K * (((2:ℝ)^t)^(γ/4) * ((2:ℝ)^t)^(γ/2) * ((2:ℝ)^t)^(-γ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hT,← Real.rpow_add hT]
      congr 2
      ring

/-- One layer of sites which are sound at one scale and not at the next one, and the lowest set. -/
theorem level (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) : ∃ (β γ : ℝ), 0 < β ∧ 0 < γ ∧ γ ≤ 1 ∧ (∀ m : ℕ, Odd (m+2) → ∃ d : ℕ,
      ∀ l φ, Windows l ρ → Window φ ρ → ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (S : Arrival) (v j t s n : ℕ) (h : Fit ν p A M S v), j + t = v → 4 ≤ t → s + 2 ≤ t → d ≤ s →
        2*(2:ℝ)^j < (16-ρ)*2^v → 1 ≤ n →
        ∀ P : (↥S.box → ℝ) → Set ↥S.box, Seen P →
          (∀ r, 0 ≤ r → r ≤ S.q → ∀ x ∈ P r, x ∈ ball S v ρ ∧ x ∈ sound S j r) →
          ∀ ε c : ℝ, 0 < ε → 0 < c → ∀ σ τ : ↥S.box → ℝ≥0∞,
          (∀ y, τ y ≤ ENNReal.ofReal B * Adaptive.onPanel S v y) →
          part S.graph σ (l.map (medium hν v S h.ready.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
            ((medium hν v S h.ready.intact.nonneg).mark φ) τ P S.q ≤
            ENNReal.ofReal (K * rate m t s β ε c (n/((2:ℝ)^v)^3)) * inflow S v σ +
              ENNReal.ofReal c * mass S.graph σ
                (l.map (medium hν v S h.ready.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
                  (fun u r => crowd P n r * leg S.graph τ u r) S.q) ∧
      ∀ (T m : ℕ) (α κ : ℝ), Tuned β γ T m α κ → ∃ t₀ : ℕ, ∀ l φ, Windows l ρ → Window φ ρ →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ) (h : Fit ν p A M S v) (σ : ↥S.box → ℝ≥0∞)
          (P : (↥S.box → ℝ) → Set ↥S.box), Seen P → (∀ r, ∀ x ∈ P r, x ∈ ball S v ρ) → t₀ ≤ v →
          ((∀ r, P r ⊆ shed S v 0 ρ r) → part S.graph σ
            (l.map (medium hν v S h.ready.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
              ((medium hν v S h.ready.intact.nonneg).mark φ) (Adaptive.onPanel S v) P S.q ≤
                ENNReal.ofReal (K * ((2:ℝ)^v)^(-κ)) * inflow S v σ) ∧
          ∀ t : ℕ, t₀ ≤ t → t ≤ v → (∀ r, P r ⊆ sound S (v-t) r ∩ shed S v (v-t+1) ρ r) → part S.graph σ
            (l.map (medium hν v S h.ready.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
              ((medium hν v S h.ready.intact.nonneg).mark φ) (Adaptive.onPanel S v) P S.q ≤
                ENNReal.ofReal (K * ((2:ℝ)^t)^(-κ)) * inflow S v σ := by
  obtain ⟨β₁,hβ₁,hr⟩ := rung (p := p) (A := A) hν hp hp' hM hρ hA
  obtain ⟨β₂,hβ₂,hb⟩ := bed (p := p) (A := A) hν hp hp' hM hρ hA
  obtain ⟨γ,hγ,hγ',hs⟩ := shed_mean (p := p) (A := A) hν hp hp' hM hρ hA
  have hβ : 0 < min β₁ β₂ := lt_min hβ₁ hβ₂
  refine ⟨min β₁ β₂,γ,hβ,hγ,hγ',fun m hm => ?_,fun T m α κ ht => ?_⟩
  · obtain ⟨d,hd⟩ := hr m hm
    refine ⟨d,fun l φ hl hφ B hB => ?_⟩
    obtain ⟨K,hK,hk⟩ := hd l φ hl hφ B hB
    refine ⟨K,hK,fun S v j t s n h hjt h4 hst hds hin hn P hP hg ε c hε hc σ τ hτ => ?_⟩
    refine (hk S v j t s n h.ready h.pristine h.record hjt h4 hst hds hin hn P hP hg ε c hε hc σ τ hτ).trans ?_
    exact add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (rate_anti hε (min_le_left _ _)) hK)) le_rfl) le_rfl
  · obtain ⟨d₁,hd₁⟩ := hr m ht.odd
    obtain ⟨d₂,hd₂⟩ := hb m ht.odd
    obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (4/(16-ρ)) (one_lt_two (α := ℝ))
    have hρ' : 0 < 16-ρ := by linarith
    refine ⟨5 + T*(d₁+d₂) + e,fun l φ hl hφ => ?_⟩
    obtain ⟨K₁,hK₁,hk₁⟩ := hd₁ l φ hl hφ 1 zero_le_one
    obtain ⟨K₂,hK₂,hk₂⟩ := hd₂ l φ hl hφ
    obtain ⟨K₃,hK₃,hk₃⟩ := hs l hl
    let a₁ := amplitude ν 1
    have ha₁ : 0 < a₁ := amplitude_pos hν 1
    let B := A/a₁
    have hB : 0 ≤ B := by positivity
    let E₁ : ℝ := 2 + 3*2^m + 2^(min β₁ β₂)
    let E₂ : ℝ := 2 + 2*2^m*B + 2^(min β₁ β₂)
    have hE₁ : 0 ≤ E₁ := by positivity
    have hE₂ : 0 ≤ E₂ := by positivity
    refine ⟨K₁*E₁ + K₂*E₂ + 2*K₃,by positivity,fun S v h σ P hP hball hv => ?_⟩
    have hq := h.ready.intact.nonneg
    have hT := ht.two
    have hdT (t : ℕ) (h₀ : 5 + T*(d₁+d₂) + e ≤ t) : d₁+d₂ ≤ t/T :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
    have hhalf (t : ℕ) (h₀ : 5 + T*(d₁+d₂) + e ≤ t) : t/T + 2 ≤ t := by
      have : t/T ≤ t/2 := Nat.div_le_div_left hT (by norm_num)
      omega
    have hgeo (t i : ℕ) (h₀ : 5 + T*(d₁+d₂) + e ≤ t) (hi : i + t ≤ v + 1) :
        2*(2:ℝ)^i < (16-ρ)*2^v := by
      have h₁ : 4 < (16-ρ)*2^t := by
        have h₂ : (2:ℝ)^e ≤ 2^t := pow_le_pow_right₀ one_le_two (by omega)
        have := (div_lt_iff₀ hρ').mp (he.trans_le h₂)
        linarith
      have h₃ : (2:ℝ)^i * 2^t ≤ 2^v * 2 := by
        rw [← pow_add,← pow_succ]
        exact pow_le_pow_right₀ one_le_two hi
      have hi₀ : (0:ℝ) < 2^i := by positivity
      have ht₀ : (0:ℝ) < 2^t := by positivity
      by_contra hn
      push Not at hn
      have h₄ := mul_le_mul_of_nonneg_right hn ht₀.le
      nlinarith [mul_lt_mul_of_pos_right h₁ (by positivity : (0:ℝ) < 2^v)]
    have hevent (t : ℕ) : ((2:ℝ)^t)^(-(γ/4)) ≤ ((2:ℝ)^t)^(-κ) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (neg_le_neg ht.event)
    constructor
    · intro hsh
      obtain ⟨hn,hx,-⟩ := quota_spec (quota_power hγ' (le_refl v))
      have hp₀ : (0:ℝ) < 2^v := by positivity
      have h₁ := hk₂ S v (v/T) (quota v (((2:ℝ)^v)^(-(γ/2)))) h.ready h.pristine h.record
        (hhalf v hv) ((by omega : d₂ ≤ d₁+d₂).trans (hdT v hv)) P hP hball (((2:ℝ)^v)^(-α))
          (((2:ℝ)^v)^(γ/4)) (by positivity) (by positivity) σ
      have hbv : (amplitude ν (2^v))⁻¹ ≤ B*((2:ℝ)^v)^3 := by
        have h₂ := (amplitude_width (ν := ν) (ρ := p) 0).trans
          (h.record.width_cube hν hp'.le (j := 0) (t := v) (by omega))
        rw [pow_zero] at h₂
        have hb₀ := amplitude_pos hν (2^v)
        rw [inv_le_iff_one_le_mul₀ hb₀]
        calc (1:ℝ) = a₁/a₁ := (div_self ha₁.ne').symm
          _ ≤ (A * ((2:ℝ)^v)^3 * amplitude ν (2^v))/a₁ := div_le_div_of_nonneg_right h₂ ha₁.le
          _ = _ := by simp only [B]; ring
      have h₃ := (bed_anti (ν := ν) (v := v) (m := m) (s := v/T) (c := ((2:ℝ)^v)^(γ/4))
        (x := (quota v (((2:ℝ)^v)^(-(γ/2))):ℝ)/((2:ℝ)^v)^3) (by positivity : 0 < ((2:ℝ)^v)^(-α))
          (min_le_right β₁ β₂)).trans (ht.bed_le hγ hbv hB (by positivity) hx)
      have h₄ := crowd_shed hν hγ hK₃ h (i := 0) (u := v) (t := v) (by omega) le_rfl hγ'
        (hk₃ S v 0 v h.ready h.pristine h.record h.three h.top (by omega) (by omega)
          (hgeo v 0 hv (by omega)) σ) (fun r _ _ => hsh r)
      refine (h₁.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left h₃ hK₂)) le_rfl) h₄)).trans ?_
      rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have h₅ := mul_le_mul_of_nonneg_left (hevent v) (by positivity : 0 ≤ 2*K₃)
      have h₆ : 0 ≤ K₁*E₁*((2:ℝ)^v)^(-κ) := by positivity
      simp only [E₂] at *
      linarith
    · intro t ht₀ htv hPt
      obtain ⟨hn,hx,-⟩ := quota_spec (quota_power hγ' htv)
      have hp₀ : (0:ℝ) < 2^t := by positivity
      have h₁ := hk₁ S v (v-t) t (t/T) (quota v (((2:ℝ)^t)^(-(γ/2)))) h.ready h.pristine h.record
        (by omega) (by omega) (hhalf t ht₀) ((by omega : d₁ ≤ d₁+d₂).trans (hdT t ht₀))
          (hgeo t (v-t) ht₀ (by omega)) hn P hP (fun r _ _ x hx' => ⟨hball r x hx',(hPt r hx').1⟩)
            (((2:ℝ)^t)^(-α)) (((2:ℝ)^t)^(γ/4)) (by positivity) (by positivity) σ
              (Adaptive.onPanel S v) (fun y => by rw [ENNReal.ofReal_one,one_mul])
      have h₃ := (rate_anti (m := m) (t := t) (s := t/T) (c := ((2:ℝ)^t)^(γ/4))
        (x := (quota v (((2:ℝ)^t)^(-(γ/2))):ℝ)/((2:ℝ)^v)^3) (by positivity : 0 < ((2:ℝ)^t)^(-α))
          (min_le_left β₁ β₂)).trans (ht.rate_le hγ (by positivity) hx)
      have h₄ := crowd_shed hν hγ hK₃ h (i := v-t+1) (u := t-1) (t := t) (by omega) htv hγ'
        (hk₃ S v (v-t+1) (t-1) h.ready h.pristine h.record h.three h.top (by omega) (by omega)
          (hgeo t (v-t+1) ht₀ (by omega)) σ) (fun r _ _ x hx' => (hPt r hx').2)
      refine (h₁.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left h₃ hK₁)) le_rfl) h₄)).trans ?_
      rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have h₅ := mul_le_mul_of_nonneg_left (hevent t) (by positivity : 0 ≤ 2*K₃)
      have h₆ : 0 ≤ K₂*E₂*((2:ℝ)^t)^(-κ) := by positivity
      simp only [E₁] at *
      linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
