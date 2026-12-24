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

/-- The inputs of the layers for one terminal weight. The separated tuples of the pool have a price
with pads and without pads, and the price is bounded against the inflow of the start. The load, the
marks, the tuples which are not separated and the lost sites are read on the whole path. -/
structure Terminal (ν : ProbabilityMeasure (SpinConfiguration 2)) (hν : IsFreeBoundaryState betaChi ν)
    (p ρ β γ : ℝ) (m D : ℕ) (C : ℝ) (D' : ℕ) (C' : ℝ) (s₀ : ℕ) (l : List (Space → ℝ)) (φ : Space → ℝ)
    (B : ℝ) (S : Arrival) (v : ℕ) (hq : 0 ≤ S.q) (h0 : (0:Site) ∈ S.box) (σ τ : ↥S.box → ℝ≥0∞)
    (I : ℝ≥0∞) (Pool : Set ↥S.box) : Prop where
  pads : ∀ j t s : ℕ, j + t = v → 4 ≤ t → s + 2 ≤ t → s₀ ≤ s → ∃ lam : ↥S.box → ℝ, 0 ≤ lam ∧
    (∀ b, τ b ≠ 0 → Priced ν p (m+2) D C h0 S.q Pool b (2^(j+t-s)) j (lam b)) ∧
      (∑ b, τ b * ENNReal.ofReal (lam b)) * inflow S v σ ≤
        ENNReal.ofReal (B * (((2:ℝ)^t)^12 * ((2:ℝ)^v)^3)) * I
  plain : ∀ s : ℕ, s + 2 ≤ v → s₀ ≤ s → ∃ lam : ↥S.box → ℝ, 0 ≤ lam ∧
    (∀ b, τ b ≠ 0 → Paired ν (m+2) D' C' S.q Pool b (2^(v-s)) (lam b)) ∧
      (∑ b, τ b * ENNReal.ofReal (lam b)) * inflow S v σ ≤
        ENNReal.ofReal (B * (((2:ℝ)^v)^12 * ((2:ℝ)^v)^3)) * I
  load : load S.graph σ (l.map (medium hν v S hq).mark : List (↥S.box → ℝ≥0∞)) τ S.q ≤
    ENNReal.ofReal B * I
  lag : final S.graph σ (l.map (medium hν v S hq).mark : List (↥S.box → ℝ≥0∞)) τ
    (fun s => lag ((medium hν v S hq).mark φ) S.q s * lag ((medium hν v S hq).mark φ) S.q s) S.q ≤
      ENNReal.ofReal B * I
  cross : ∀ i u, i + u = v → final S.graph σ
    (l.map (medium hν v S hq).mark : List (↥S.box → ℝ≥0∞)) τ
      (crossing S.q (ball S v ρ) (Relative.Probe.base S.o v) i (5+u) m) S.q ≤ ENNReal.ofReal
        (B * (((2:ℝ)^v)^3 * amplitude ν (2^v))^(m+2) * ((2:ℝ)^u)^(-β)) * I
  shed : ∀ i u : ℕ, i + u = v → 4 ≤ u → 2*(2:ℝ)^i < (16-ρ)*2^v → mass S.graph σ
    (l.map (medium hν v S hq).mark : List (↥S.box → ℝ≥0∞))
      (fun u r => (medium hν v S hq).size (shed S v i ρ r) * leg S.graph τ u r) S.q ≤
        ENNReal.ofReal (B * ((2:ℝ)^u)^(-γ)) * I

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

/-- The event of many sites in a set without sound sites at the scale 2^i. -/
theorem crowd_shed (hν : IsFreeBoundaryState betaChi ν) {γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K)
    {S : Arrival} {v i u t : ℕ} (h : Fit ν p A M S v) (htu : t ≤ u + 1) (htv : t ≤ v) (hγ' : γ ≤ 1)
    {σ τ : ↥S.box → ℝ≥0∞} {J : ℝ≥0∞} {L : List (↥S.box → ℝ≥0∞)}
    (hs : mass S.graph σ L (fun u r => (medium hν v S h.ready.intact.nonneg).size (shed S v i ρ r) *
      leg S.graph τ u r) S.q ≤ ENNReal.ofReal (K * ((2:ℝ)^u)^(-γ)) * J)
    {P : (↥S.box → ℝ) → Set ↥S.box} (hP : ∀ r, 0 ≤ r → r ≤ S.q → P r ⊆ shed S v i ρ r) :
    ENNReal.ofReal (((2:ℝ)^t)^(γ/4)) * mass S.graph σ L (fun u r =>
      crowd P (quota v (((2:ℝ)^t)^(-(γ/2)))) r * leg S.graph τ u r) S.q ≤
        ENNReal.ofReal (2*K * ((2:ℝ)^t)^(-(γ/4))) * J := by
  have hq := h.ready.intact.nonneg
  let N := medium hν v S hq
  have hT : (0:ℝ) < 2^t := by positivity
  have hT₁ : (1:ℝ) ≤ 2^t := one_le_pow₀ one_le_two
  obtain ⟨hn,-,hn'⟩ := quota_spec (quota_power hγ' htv)
  set n := quota v (((2:ℝ)^t)^(-(γ/2)))
  have e₁ : (((2:ℝ)^t)^(-(γ/2)))⁻¹ = ((2:ℝ)^t)^(γ/2) := by rw [← Real.rpow_neg hT.le,neg_neg]
  rw [e₁] at hn'
  have hm : ∀ w, Measurable fun r => N.size (shed S v i ρ r) * leg S.graph τ w r :=
    fun w => (size_measurable N (shed_seen S v i ρ)).mul (measurable_leg S.graph _ w)
  have h₁ : mass S.graph σ L (fun u r => crowd P n r * leg S.graph τ u r) S.q ≤
      ENNReal.ofReal (((2:ℝ)^t)^(γ/2)) * mass S.graph σ L (fun u r => N.size (shed S v i ρ r) *
        leg S.graph τ u r) S.q := by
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

/-- The layers below the first one, for any terminal weight with these inputs. -/
theorem level (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) {β γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1) {T m : ℕ} {α κ : ℝ}
    (ht : Tuned β γ T m α κ) {D D' : ℕ} {C C' : ℝ} (hD : 0 < D) (hC : 0 < C) (hD' : 0 < D') (hC' : 0 < C')
    (s₀ : ℕ) : ∃ t₀ : ℕ, ∀ l φ, Windows l ρ → Window φ ρ → ∀ B : ℝ, 0 ≤ B →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ) (h : Fit ν p A M S v) (σ τ : ↥S.box → ℝ≥0∞)
          (I : ℝ≥0∞) (Pool : Set ↥S.box), Terminal ν hν p ρ β γ m D C D' C' s₀ l φ B S v
            h.ready.intact.nonneg h.ready.intact.origin σ τ I Pool →
          ∀ (P : (↥S.box → ℝ) → Set ↥S.box), Seen P → (∀ r, ∀ x ∈ P r, x ∈ ball S v ρ) →
          (∀ r, ∀ x ∈ P r, x ∈ Pool) → t₀ ≤ v →
          ((∀ r, P r ⊆ shed S v 0 ρ r) → part S.graph σ
            (l.map (medium hν v S h.ready.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
              ((medium hν v S h.ready.intact.nonneg).mark φ) τ P S.q ≤
                ENNReal.ofReal (K * ((2:ℝ)^v)^(-κ)) * I) ∧
          ∀ t : ℕ, t₀ ≤ t → t ≤ v → (∀ r, P r ⊆ sound S (v-t) r ∩ shed S v (v-t+1) ρ r) → part S.graph σ
            (l.map (medium hν v S h.ready.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
              ((medium hν v S h.ready.intact.nonneg).mark φ) τ P S.q ≤
                ENNReal.ofReal (K * ((2:ℝ)^t)^(-κ)) * I := by
  obtain ⟨d₁,hd₁⟩ := rung_end (p := p) (A := A) (ρ := ρ) (M := M) hν hp hp' hM hρ hA β m hD hC
  obtain ⟨d₂,hd₂⟩ := bed_end (p := p) (A := A) (ρ := ρ) (M := M) hν hp hp' hM hρ hA β m hD' hC'
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (4/(16-ρ)) (one_lt_two (α := ℝ))
  have hρ' : 0 < 16-ρ := by linarith
  refine ⟨5 + T*(d₁+d₂+s₀) + e,fun l φ hl hφ B₀ hB₀ => ?_⟩
  obtain ⟨K₁,hK₁,hk₁⟩ := hd₁ l φ hl hφ B₀ hB₀
  obtain ⟨K₂,hK₂,hk₂⟩ := hd₂ l φ hl hφ B₀ hB₀
  let a₁ := amplitude ν 1
  have ha₁ : 0 < a₁ := amplitude_pos hν 1
  let B := A/a₁
  have hB : 0 ≤ B := by positivity
  let E₁ : ℝ := 2 + 3*2^m + 2^β
  let E₂ : ℝ := 2 + 2*2^m*B + 2^β
  have hE₁ : 0 ≤ E₁ := by positivity
  have hE₂ : 0 ≤ E₂ := by positivity
  refine ⟨K₁*E₁ + K₂*E₂ + 2*B₀,by positivity,fun S v h σ τ I Pool hT₀ P hP hball hPool hv => ?_⟩
  have hT := ht.two
  have hdT (t : ℕ) (h₀ : 5 + T*(d₁+d₂+s₀) + e ≤ t) : d₁+d₂+s₀ ≤ t/T :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
  have hhalf (t : ℕ) (h₀ : 5 + T*(d₁+d₂+s₀) + e ≤ t) : t/T + 2 ≤ t := by
    have : t/T ≤ t/2 := Nat.div_le_div_left hT (by norm_num)
    omega
  have hgeo (t i : ℕ) (h₀ : 5 + T*(d₁+d₂+s₀) + e ≤ t) (hi : i + t ≤ v + 1) :
      2*(2:ℝ)^i < (16-ρ)*2^v := by
    have h₁ : 4 < (16-ρ)*2^t := by
      have h₂ : (2:ℝ)^e ≤ 2^t := pow_le_pow_right₀ one_le_two (by omega)
      have := (div_lt_iff₀ hρ').mp (he.trans_le h₂)
      linarith
    have h₃ : (2:ℝ)^i * 2^t ≤ 2^v * 2 := by
      rw [← pow_add,← pow_succ]
      exact pow_le_pow_right₀ one_le_two hi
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
    obtain ⟨lam,hlam,hpr,hE⟩ := hT₀.plain (v/T) (hhalf v hv) ((by omega : s₀ ≤ d₁+d₂+s₀).trans (hdT v hv))
    have h₁ := hk₂ S v (v/T) (quota v (((2:ℝ)^v)^(-(γ/2)))) h.ready h.pristine h.record
      (hhalf v hv) ((by omega : d₂ ≤ d₁+d₂+s₀).trans (hdT v hv)) P hP hball (((2:ℝ)^v)^(-α))
        (((2:ℝ)^v)^(γ/4)) (by positivity) (by positivity) σ τ Pool lam I hlam hpr hPool hE hT₀.load
          hT₀.lag hT₀.cross
    have hbv : (amplitude ν (2^v))⁻¹ ≤ B*((2:ℝ)^v)^3 := by
      have h₂ := (amplitude_width (ν := ν) (ρ := p) 0).trans
        (h.record.width_cube hν hp'.le (j := 0) (t := v) (by omega))
      rw [pow_zero] at h₂
      have hb₀ := amplitude_pos hν (2^v)
      rw [inv_le_iff_one_le_mul₀ hb₀]
      calc (1:ℝ) = a₁/a₁ := (div_self ha₁.ne').symm
        _ ≤ (A * ((2:ℝ)^v)^3 * amplitude ν (2^v))/a₁ := div_le_div_of_nonneg_right h₂ ha₁.le
        _ = _ := by simp only [B]; ring
    have h₃ := ht.bed_le hγ hbv hB (by positivity) hx
    have h₄ := crowd_shed hν hγ hB₀ h (i := 0) (u := v) (t := v) (by omega) le_rfl hγ'
      (hT₀.shed 0 v (by omega) (by omega) (hgeo v 0 hv (by omega))) (fun r _ _ => hsh r)
    refine (h₁.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left h₃ hK₂)) le_rfl) h₄)).trans ?_
    rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have h₅ := mul_le_mul_of_nonneg_left (hevent v) (by positivity : 0 ≤ 2*B₀)
    have h₆ : 0 ≤ K₁*E₁*((2:ℝ)^v)^(-κ) := by positivity
    simp only [E₂] at *
    linarith
  · intro t ht₀ htv hPt
    obtain ⟨hn,hx,-⟩ := quota_spec (quota_power hγ' htv)
    obtain ⟨lam,hlam,hpr,hE⟩ := hT₀.pads (v-t) t (t/T) (by omega) (by omega) (hhalf t ht₀)
      ((by omega : s₀ ≤ d₁+d₂+s₀).trans (hdT t ht₀))
    have h₁ := hk₁ S v (v-t) t (t/T) (quota v (((2:ℝ)^t)^(-(γ/2)))) h.ready h.pristine h.record
      (by omega) (by omega) (hhalf t ht₀) ((by omega : d₁ ≤ d₁+d₂+s₀).trans (hdT t ht₀))
        (hgeo t (v-t) ht₀ (by omega)) hn P hP (fun r _ _ x hx' => ⟨hball r x hx',(hPt r hx').1⟩)
          (((2:ℝ)^t)^(-α)) (((2:ℝ)^t)^(γ/4)) (by positivity) (by positivity) σ τ Pool lam I hlam hpr hPool
            hE hT₀.load hT₀.lag hT₀.cross
    have h₃ := ht.rate_le hγ (by positivity) hx
    have h₄ := crowd_shed hν hγ hB₀ h (i := v-t+1) (u := t-1) (t := t) (by omega) htv hγ'
      (hT₀.shed (v-t+1) (t-1) (by omega) (by omega) (hgeo t (v-t+1) ht₀ (by omega)))
        (fun r _ _ x hx' => (hPt r hx').2)
    refine (h₁.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left h₃ hK₁)) le_rfl) h₄)).trans ?_
    rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have h₅ := mul_le_mul_of_nonneg_left (hevent t) (by positivity : 0 ≤ 2*B₀)
    have h₆ : 0 ≤ K₂*E₂*((2:ℝ)^t)^(-κ) := by positivity
    simp only [E₁] at *
    linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
