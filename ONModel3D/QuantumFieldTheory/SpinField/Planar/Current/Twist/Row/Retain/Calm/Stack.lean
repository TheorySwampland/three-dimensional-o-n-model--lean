module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Bed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Rung

/-! Intermediate and last scales for a terminal weight on an arrival graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Chain Bridge.Chain.Marks
open Height.Wave (Space)
open Long.Cone.State (Window)
open Qualification (amplitude amplitude_pos)
open Long.Cone.Order (final leg Windows Seen mass_scale mass_mono measurable_leg)
open Long.Cone.Calm (crowd quota quota_spec quota_power crowd_size size_measurable size_mono Tuned rate)
open Arrival
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A : ℝ}

open Adaptive (amplitude_width)

/-- The layers below the first one, for any terminal weight with these inputs. -/
theorem level (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) {β γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1) {T m : ℕ} {α κ : ℝ}
    (ht : Tuned β γ T m α κ) {D D' : ℕ} {C C' : ℝ} (hD : 0 < D) (hC : 0 < C) (hD' : 0 < D') (hC' : 0 < C')
    (s₀ : ℕ) : ∃ t₀ : ℕ, ∀ l φ, Windows l ρ → Window φ ρ → ∀ B : ℝ, 0 ≤ B →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ) (h : Fit ν p A M S v) (_ : 2*(l.length+(m+1)) ≤ v) (σ τ : S.I → ℝ≥0∞)
          (I : ℝ≥0∞) (Pool : Set S.I), Terminal ν hν p ρ β γ m D C D' C' s₀ l φ B S v
            h.ready.nonneg σ τ I Pool →
          ∀ (P : (S.I → ℝ) → Set S.I), Seen P → (∀ r, ∀ x ∈ P r, x ∈ ball S v ρ) →
          (∀ r, ∀ x ∈ P r, x ∈ Pool) → t₀ ≤ v →
          ((∀ r, P r ⊆ shed S v 0 ρ r) → Long.Cone.Order.part S.graph σ
            (l.map (medium hν v S h.ready.nonneg).mark : List (S.I → ℝ≥0∞))
              ((medium hν v S h.ready.nonneg).mark φ) τ P S.q ≤
                ENNReal.ofReal (K * ((2:ℝ)^v)^(-κ)) * I) ∧
          ∀ t : ℕ, t₀ ≤ t → t ≤ v → (∀ r, P r ⊆ sound S (v-t) r ∩ shed S v (v-t+1) ρ r) → Long.Cone.Order.part S.graph σ
            (l.map (medium hν v S h.ready.nonneg).mark : List (S.I → ℝ≥0∞))
              ((medium hν v S h.ready.nonneg).mark φ) τ P S.q ≤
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
  refine ⟨K₁*E₁ + K₂*E₂ + 2*B₀,by positivity,fun S v h hlv σ τ I Pool hT₀ P hP hball hPool hv => ?_⟩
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
    have h₁ := hk₂ S v (v/T) (quota v (((2:ℝ)^v)^(-(γ/2)))) h hlv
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
    have h₁ := hk₁ S v (v-t) t (t/T) (quota v (((2:ℝ)^t)^(-(γ/2)))) h hlv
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
