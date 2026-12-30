module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Vanish
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The limit argument for two kept readings. A sequence of cells against
the claim would give a rare event outside that carries a fixed part of
the product of the inner readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction (freeCube)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {L k : ℕ} {ε : ℝ}

theorem twice (hν : IsFreeBoundaryState betaChi ν) (hs : Sealed ν) (hk : 1 ≤ k) (hL : 512 ≤ L) {A : ℕ} (hA : L+257 ≤ A)
    (hε : 0 < ε) {η : ℝ} (hη : 0 < η) : ∃ T : ℝ, 0 < T ∧ ∀ᶠ m : ℕ in atTop, ∀ D : ℝ, T ≤ D →
      (∫ σ, |level ν m σ|^k ∂(freeCube (32*(2*m+1))).toMeasure) ≤ D^k → ∀ δ : ℝ, |δ| = 1 →
        (∫ σ, twin ν m L k A (T*D) ε δ σ ∂ν.toMeasure) ≤ η * (D^k)^2 := by
  by_contra hcon
  have hc (i : ℕ) : ∃ m : ℕ, i ≤ m ∧ 1 ≤ m ∧ ∃ D δ : ℝ, (i:ℝ)+1 ≤ D ∧ |δ| = 1 ∧
      (∫ σ, |level ν m σ|^k ∂(freeCube (32*(2*m+1))).toMeasure) ≤ D^k ∧
        η * (D^k)^2 < ∫ σ, twin ν m L k A (((i:ℝ)+1)*D) ε δ σ ∂ν.toMeasure := by
    by_contra h
    refine hcon ⟨(i:ℝ)+1,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop (max i 1)] with m hm D hD hd δ hδ
    by_contra h'
    exact h ⟨m,(le_max_left _ _).trans hm,(le_max_right _ _).trans hm,D,δ,hD,hδ,hd,not_le.mp h'⟩
  choose m hm hm₁ D δ hD hδ hd hbad using hc
  let ρ (i : ℕ) := (2*A+L+64)*(2*m i+1)
  have hρ : Tendsto ρ atTop atTop := tendsto_atTop_mono (fun i => by
    calc
      i ≤ 1*(2*m i+1) := by have := hm i; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)) tendsto_id
  obtain ⟨φ,hφ,d,hd₁,hX⟩ := hs ρ hρ
  let l := d*(2*A+L+64)+2*A+L+6
  let y := partner A
  have hy (j : Fin 3) : 0 ≤ y j ∧ y j ≤ 2*A := by
    by_cases hj : j = 2
    · subst hj; simp only [y,partner,Pi.single_eq_same]; omega
    · simp only [y,partner,Pi.single_eq_of_ne hj]; omega
  have hy₂ : y 2 = 2*A := Pi.single_eq_same ..
  have hl₀ : 2*A+L+6 ≤ l := by simp only [l]; omega
  have hin : around y L ⊆ box l := fun u hu => mem_box_iff.mpr fun j => by
    have h₁ := mem_around.mp hu j
    have h₂ := hy j
    omega
  have hdis : Disjoint (box L) (around y L) := disjoint_left.mpr fun u h₁ h₂ => by
    have h₃ := mem_box_iff.mp h₁ 2
    have h₄ := mem_around.mp h₂ 2
    omega
  have hfar : ∃ j, 512 < |y j| := ⟨2,by rw [hy₂,lt_abs]; omega⟩
  obtain ⟨C₁,hC₁,hb⟩ := kept_bound
  obtain ⟨C₂,hC₂,hfree⟩ := twin_free
  obtain ⟨C₃,hC₃,hrare⟩ := outer_rare (ε := ε)
  obtain ⟨C,hC,hU⟩ := exterior_form hν (l := l) (by omega)
  choose U F hUF hUm hUd hF using fun i => hU (m (φ i)) (hm₁ (φ i))
  let T (i : ℕ) : ℝ := (φ i:ℝ)+1
  have hT (i : ℕ) : 1 ≤ T i := by simp only [T]; linarith only [(Nat.cast_nonneg (φ i) : (0:ℝ) ≤ φ i)]
  have hT₀ (i : ℕ) : 0 < T i := zero_lt_one.trans_le (hT i)
  have hTD (i : ℕ) : T i ≤ D (φ i) := hD (φ i)
  have hD₁ (i : ℕ) : 1 ≤ D (φ i) := (hT i).trans (hTD i)
  have hD₀ (i : ℕ) : 0 < D (φ i) := zero_lt_one.trans_le (hD₁ i)
  have hTlim : Tendsto T atTop atTop := tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  let K (i : ℕ) := twin ν (m (φ i)) L k A (T i*D (φ i)) ε (δ (φ i))
  let c (i : ℕ) : ℝ := (C₂*(D (φ i)^k)^2)⁻¹
  have hc₀ (i : ℕ) : 0 < C₂*(D (φ i)^k)^2 := by have := hD₀ i; positivity
  let X (i : ℕ) (σ : Ω) := c i * K i σ
  let Ev (i : ℕ) := {σ | ε*(T i*D (φ i))/4 < |U i σ|}
  have hlim := hX X (fun i => by
      have h := twin_local ν (m (φ i)) L k A (T i*D (φ i)) ε (δ (φ i))
      obtain ⟨B,hB⟩ := h.bounded.2
      exact ⟨⟨h.bounded.1.const_mul _,|c i| * B,fun σ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hB σ) (abs_nonneg _)⟩,fun σ τ he => congrArg (c i * ·) (h.reads he)⟩)
    (fun i σ => mul_nonneg (inv_pos.mpr (hc₀ i)).le (twin_nonneg σ))
    (fun i => by
      have h := hfree ν (m (φ i)) L k A (T i*D (φ i)) ε (δ (φ i)) _ hA (hd (φ i))
      change (∫ σ, c i * K i σ ∂_) ≤ 1
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left h (inv_pos.mpr (hc₀ i)).le).trans_eq (inv_mul_cancel₀ (hc₀ i).ne'))
    Ev (fun i => measurableSet_lt measurable_const (hUm i).abs)
    (fun i σ τ he => by
      have h := hUd i (x := σ) (y := τ) fun x hx => he x fun hx' => hx (mem_coe.mpr (Critical.Cut.box_subset ?_ (mem_coe.mp hx')))
      · change (_ < |U i σ|) = (_ < |U i τ|)
        rw [h]
      · change d*((2*A+L+64)*(2*m (φ i)+1)) ≤ (l-5)*(2*m (φ i)+1)
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by simp only [l]; omega))
    (by
      have hz : Tendsto (fun i => (((box l).card*C₃+C 1)*(4/ε))/T i) atTop (𝓝 0) := hTlim.const_div_atTop _
      refine squeeze_zero (fun i => measureReal_nonneg) (fun i => ?_) hz
      have hE := (hF i).moment le_rfl
      simp only [pow_one] at hE
      have hi : Integrable (F i) ν.toMeasure := by
        obtain ⟨B,hB⟩ := (hF i).bounded
        exact Integrable.of_bound (hF i).measurable.aestronglyMeasurable B (.of_forall hB)
      exact hrare ν hν (m (φ i)) l k hk (U i) (F i) (C 1) (D (φ i)) (T i) (hT₀ i) (hD₁ i) hε (hUF i) hi hE (hd (φ i)))
  let n : ℝ := (box l).card
  have hsmall : Tendsto (fun i => C₂*(∫ σ in Ev i, X i σ ∂ν.toMeasure) + n*(C₁^3*((4*n/ε)/T i)^k) + ((4/ε)^(2*k)*C (2*k)^(2*k))/T i)
      atTop (𝓝 0) := by
    have h₁ := hlim.const_mul C₂
    have h₂ := (((hTlim.const_div_atTop (4*n/ε)).pow k).const_mul (C₁^3)).const_mul n
    have h₃ := hTlim.const_div_atTop ((4/ε)^(2*k)*C (2*k)^(2*k))
    have h := (h₁.add h₂).add h₃
    rwa [zero_pow (by omega),mul_zero,mul_zero,mul_zero,add_zero,add_zero] at h
  obtain ⟨i,hi⟩ := (hsmall.eventually (gt_mem_nhds hη)).exists
  have hDk : T i ≤ (D (φ i)^k)^2 := by
    have h₁ : D (φ i) ≤ D (φ i)^k := le_self_pow₀ (hD₁ i) (by omega)
    exact ((hTD i).trans h₁).trans (le_self_pow₀ ((hD₁ i).trans h₁) two_ne_zero)
  have hFi : Integrable (fun σ => |F i σ|^(2*k)) ν.toMeasure := by
    obtain ⟨B,hB⟩ := (hF i).bounded
    exact Integrable.of_bound ((hF i).measurable.abs.pow_const _).aestronglyMeasurable (B^(2*k)) (.of_forall fun σ => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB σ) _)
  have hmain := (hbad (φ i)).trans_le (hb ν hν (m (φ i)) L l k y hL (by omega) hin hdis hfar (T i) (D (φ i)) ε (δ (φ i)) (hT₀ i) (hD₀ i) hε
    (hδ (φ i)) (U i) (F i) _ (hUF i) (hUm i) hFi ((hF i).moment (by omega)) (hd (φ i)))
  let Q := (D (φ i)^k)^2
  have hQ : 0 < Q := by have := hD₀ i; positivity
  have e₁ : (∫ σ in Ev i, K i σ ∂ν.toMeasure) = Q*(C₂*∫ σ in Ev i, X i σ ∂ν.toMeasure) := by
    have : (∫ σ in Ev i, X i σ ∂ν.toMeasure) = c i * ∫ σ in Ev i, K i σ ∂ν.toMeasure := integral_const_mul _ _
    rw [this,← mul_assoc,← mul_assoc,mul_comm Q C₂,mul_inv_cancel₀ (hc₀ i).ne',one_mul]
  have e₂ : 4*n/(ε*T i) = (4*n/ε)/T i := by rw [div_div]
  have e₃ : (4/ε)^(2*k)*C (2*k)^(2*k) ≤ Q*(((4/ε)^(2*k)*C (2*k)^(2*k))/T i) := by
    have h₀ : 0 ≤ (4/ε)^(2*k)*C (2*k)^(2*k) := mul_nonneg (by positivity) (pow_nonneg (hC _) _)
    rw [mul_div_assoc',le_div_iff₀ (hT₀ i),mul_comm]
    exact mul_le_mul_of_nonneg_right hDk h₀
  change η*Q < (∫ σ in Ev i, K i σ ∂ν.toMeasure) + n*(C₁^3*(Q*(4*n/(ε*T i))^k)) + _ at hmain
  rw [e₁,e₂] at hmain
  have hfin := mul_lt_mul_of_pos_left hi hQ
  have hexp : Q*(C₂*(∫ σ in Ev i, X i σ ∂ν.toMeasure) + n*(C₁^3*((4*n/ε)/T i)^k) + ((4/ε)^(2*k)*C (2*k)^(2*k))/T i) =
      Q*(C₂*∫ σ in Ev i, X i σ ∂ν.toMeasure) + n*(C₁^3*(Q*((4*n/ε)/T i)^k)) + Q*(((4/ε)^(2*k)*C (2*k)^(2*k))/T i) := by ring
  rw [hexp] at hfin
  linarith only [hmain,hfin,e₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
