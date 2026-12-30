module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Family.Linear
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Score
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Gain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The cost of a mixture. The mean relative entropy of the parts exceeds
that of the mixture by the information about the label. This information
grows with the algebra and is at most the entropy of the weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative

open Complex Filter MeasureTheory Set
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand scaledReference scaledReference_integral)
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {s Ω ψ : H}

/-- A state has no entropy relative to itself. -/
theorem relative_self (M : VonNeumannAlgebra H) (hs : ‖s‖ = 1) :
    IntegrableOn (integrand (score M (expect s) (expect s))) (Ioi 0) ∧
      relative M (expect s) (expect s) = 0 := by
  have h (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : integrand (score M (expect s) (expect s)) t = 0 := by
    have ht' : (0:ℝ) < t := ht
    refine le_antisymm (sub_nonpos.mpr (ciSup_le fun X => ?_)) (integrand_nonneg M hs hs ht')
    rw [score_term]
    have h₁ : (⟪s, X.val s⟫_ℂ).re ≤ ‖X.val s‖ :=
      (re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by rw [hs, one_mul]))
    have h₂ : (⟪s, X.val s⟫_ℂ).re ≤ ‖star X.val s‖ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
      exact (re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by rw [hs, mul_one]))
    have hp : 0 < 1 + t := by linarith only [ht']
    rw [le_div_iff₀ hp]
    have h₃ := sq_nonneg ((1+t) * ‖X.val s‖ - 1)
    have h₄ := sq_nonneg ((1+t) * ‖star X.val s‖ - 1)
    have h₅ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*t*(1+t) by positivity)
    have h₆ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*(1+t) by positivity)
    have h₇ : 0 ≤ (1+t) * (1 - (2 * (⟪s, X.val s⟫_ℂ).re -
        (t * ‖X.val s‖ ^ 2 + ‖star X.val s‖ ^ 2)) * (1+t)) := by
      linarith only [mul_nonneg ht'.le h₃,h₄,h₅,h₆]
    linarith only [nonneg_of_mul_nonneg_right h₇ hp]
  refine ⟨(integrableOn_congr_fun h measurableSet_Ioi).mpr integrableOn_zero,?_⟩
  exact (setIntegral_congr_fun measurableSet_Ioi h).trans (by simp)

/-- A part of a mixture has entropy at most the logarithm of its weight. -/
theorem relative_part {p : ℝ} (hp : 0 < p) (hψ : ‖ψ‖ = 1) (hs : ‖s‖ = 1)
    (hd : ∀ X ∈ M, p * ‖X ψ‖ ^ 2 ≤ ‖X s‖ ^ 2) :
    IntegrableOn (integrand (score M (expect ψ) (expect s))) (Ioi 0) ∧
      relative M (expect ψ) (expect s) ≤ -Real.log p := by
  obtain ⟨hi,h₀⟩ := relative_self M hψ
  obtain ⟨hr,he⟩ := scaledReference_integral hi hp
  have hb (t : ℝ) (ht : 0 < t) : integrand (score M (expect ψ) (expect s)) t ≤
      integrand (scaledReference (score M (expect ψ) (expect ψ)) p) t := by
    have hta : 0 < t/p := div_pos ht hp
    refine sub_le_sub_right (ciSup_le fun X => ?_) _
    let Y : ↥M := ⟨(p:ℂ) • X.val,M.toStarSubalgebra.smul_mem X.property _⟩
    have hb := le_ciSup (bounded M ψ ψ hta) Y
    rw [score_term] at hb ⊢
    have h₁ : ⟪ψ, Y.val ψ⟫_ℂ = p * ⟪ψ, X.val ψ⟫_ℂ := by
      change ⟪ψ, (p:ℂ) • X.val ψ⟫_ℂ = _
      rw [inner_smul_right]
    have h₂ : ‖Y.val ψ‖ = p * ‖X.val ψ‖ := by
      change ‖(p:ℂ) • X.val ψ‖ = _
      rw [norm_smul, norm_real, Real.norm_of_nonneg hp.le]
    have h₃ : ‖star Y.val ψ‖ = p * ‖star X.val ψ‖ := by
      change ‖star ((p:ℂ) • X.val) ψ‖ = _
      rw [star_smul, RCLike.star_def, conj_ofReal, smul_apply, norm_smul, norm_real,
        Real.norm_of_nonneg hp.le]
    rw [h₁, h₂, h₃, re_ofReal_mul] at hb
    change _ ≤ p⁻¹ * score M (expect ψ) (expect ψ) (t/p)
    rw [le_inv_mul_iff₀ hp]
    refine le_trans ?_ hb
    have h₅ := mul_le_mul_of_nonneg_left (hd _ (star_mem X.property)) hp.le
    have h₆ : t/p * (p * ‖X.val ψ‖) ^ 2 = p * (t * ‖X.val ψ‖ ^ 2) := by
      field_simp
    rw [h₆]
    linarith only [h₅]
  have hi' : IntegrableOn (integrand (score M (expect ψ) (expect s))) (Ioi 0) := by
    refine hr.mono' (measurable M ψ s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (integrand_nonneg M hψ hs ht)]
    exact hb t ht
  refine ⟨hi',?_⟩
  have hm := setIntegral_mono_on hi' hr measurableSet_Ioi hb
  change relative M (expect ψ) (expect s) ≤ _ at hm
  refine hm.trans_eq ?_
  change UniqueCFT.Entropy.Kosaki.entropyIntegral _ = _
  rw [he]
  change relative M (expect ψ) (expect ψ) - Real.log p = _
  rw [h₀, zero_sub]

variable {n : ℕ} {p : Fin n → ℝ} {φ : Fin n → H}

/-- The mixture of the vector states φ with weights p is the state of s. -/
structure Mixes (M : VonNeumannAlgebra H) (p : Fin n → ℝ) (φ : Fin n → H) (s : H) : Prop where
  pos : ∀ i, 0 < p i
  unit : ∀ i, ‖φ i‖ = 1
  whole : ‖s‖ = 1
  state : ∀ X ∈ M, ⟪s, X s⟫_ℂ = ∑ i, (p i : ℂ) * ⟪φ i, X (φ i)⟫_ℂ

theorem Mixes.mono (h : Mixes N p φ s) (hM : M ≤ N) : Mixes M p φ s :=
  ⟨h.pos,h.unit,h.whole,fun X hX => h.state X (hM hX)⟩

theorem Mixes.dominated (h : Mixes M p φ s) (i : Fin n) {X : H →L[ℂ] H} (hX : X ∈ M) :
    p i * ‖X (φ i)‖ ^ 2 ≤ ‖X s‖ ^ 2 := by
  have hn (x : H) : ⟪x, (star X * X) x⟫_ℂ = ((‖X x‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪x, star X (X x)⟫_ℂ = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hs := h.state _ (mul_mem (star_mem hX) hX)
  simp only [hn] at hs
  have hs' : ‖X s‖ ^ 2 = ∑ i, p i * ‖X (φ i)‖ ^ 2 := by exact_mod_cast hs
  rw [hs']
  exact Finset.single_le_sum (f := fun i => p i * ‖X (φ i)‖ ^ 2)
    (fun j _ => mul_nonneg (h.pos j).le (sq_nonneg _)) (Finset.mem_univ i)

/-- The mean entropy of the parts is that of the mixture plus the mean
entropy of the parts relative to the mixture. -/
theorem Mixes.donald (h : Mixes M p φ s) (r : Regular M Ω s)
    (hr : ∀ i, Regular M Ω (φ i))
    (hi : ∀ i, IntegrableOn (integrand (score M (expect (φ i)) (expect Ω))) (Ioi 0))
    (hi' : IntegrableOn (integrand (score M (expect s) (expect Ω))) (Ioi 0)) :
    ∑ i, p i * relative M (expect (φ i)) (expect Ω) =
      relative M (expect s) (expect Ω) + ∑ i, p i * relative M (expect (φ i)) (expect s) := by
  have hf (i : Fin n) := relative_part (h.pos i) (h.unit i) h.whole fun X hX => h.dominated i hX
  have hd (i : Fin n) := Family.hasDerivAt_cocycle r (hr i)
    ⟨r.last,r.last',(hr i).last,(hr i).last'⟩ (h.unit i) (hi i) (hf i).1
  have hs := Family.hasDerivAt_cocycle r r ⟨r.last,r.last',r.last,r.last'⟩ h.whole hi'
    (relative_self M h.whole).1
  rw [(relative_self M h.whole).2, sub_zero] at hs
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hd i).const_mul (p i : ℂ)
  have he : (fun t : ℝ => ∑ i, (p i : ℂ) * ⟪φ i, Family.cocycle r t (φ i)⟫_ℂ) =
      fun t => ⟪s, Family.cocycle r t s⟫_ℂ :=
    funext fun t => (h.state _ (Family.cocycle_mem r t)).symm
  rw [he] at hsum
  have hu := hs.unique hsum
  have hc : I * ((relative M (expect s) (expect Ω) / (2 * Real.pi) : ℝ) : ℂ) =
      I * ((∑ i, p i * ((relative M (expect (φ i)) (expect Ω) -
        relative M (expect (φ i)) (expect s)) / (2 * Real.pi)) : ℝ) : ℂ) := by
    rw [hu]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hz := ofReal_injective (mul_left_cancel₀ I_ne_zero hc)
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hq : ∑ i, p i * ((relative M (expect (φ i)) (expect Ω) -
      relative M (expect (φ i)) (expect s)) / (2 * Real.pi)) =
      (∑ i, p i * relative M (expect (φ i)) (expect Ω) -
        ∑ i, p i * relative M (expect (φ i)) (expect s)) / (2 * Real.pi) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hq, div_left_inj₀ hπ] at hz
  linarith only [hz]

/-- The information about the label grows with the algebra. -/
theorem Mixes.excess_mono (h : Mixes N p φ s) (hM : M ≤ N) (hΩ : ‖Ω‖ = 1)
    (rM : Regular M Ω s) (rN : Regular N Ω s) (hrM : ∀ i, Regular M Ω (φ i))
    (hrN : ∀ i, Regular N Ω (φ i))
    (hi : ∀ i, IntegrableOn (integrand (score N (expect (φ i)) (expect Ω))) (Ioi 0))
    (hi' : IntegrableOn (integrand (score N (expect s) (expect Ω))) (Ioi 0)) :
    relative N (expect s) (expect Ω) - relative M (expect s) (expect Ω) ≤
      ∑ i, p i * (relative N (expect (φ i)) (expect Ω) - relative M (expect (φ i)) (expect Ω)) := by
  have h₁ := h.donald rN hrN hi hi'
  have h₂ := (h.mono hM).donald rM hrM (fun i => integrable_mono hM (h.unit i) hΩ (hi i))
    (integrable_mono hM h.whole hΩ hi')
  have h₃ : ∑ i, p i * relative M (expect (φ i)) (expect s) ≤
      ∑ i, p i * relative N (expect (φ i)) (expect s) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (relative_mono hM (h.unit i) h.whole (relative_part (h.pos i) (h.unit i) h.whole
        fun X hX => h.dominated i hX).1) (h.pos i).le
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith only [h₁,h₂,h₃]

/-- The information about the label is at most the entropy of the weights. -/
theorem Mixes.excess_le (h : Mixes M p φ s) (r : Regular M Ω s)
    (hr : ∀ i, Regular M Ω (φ i))
    (hi : ∀ i, IntegrableOn (integrand (score M (expect (φ i)) (expect Ω))) (Ioi 0))
    (hi' : IntegrableOn (integrand (score M (expect s) (expect Ω))) (Ioi 0)) :
    0 ≤ ∑ i, p i * relative M (expect (φ i)) (expect Ω) - relative M (expect s) (expect Ω) ∧
      ∑ i, p i * relative M (expect (φ i)) (expect Ω) - relative M (expect s) (expect Ω) ≤
        ∑ i, p i * -Real.log (p i) := by
  rw [h.donald r hr hi hi', add_sub_cancel_left]
  exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (h.pos i).le
      (relative_nonneg M (h.unit i) h.whole),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (relative_part (h.pos i) (h.unit i)
      h.whole fun X hX => h.dominated i hX).2 (h.pos i).le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative
