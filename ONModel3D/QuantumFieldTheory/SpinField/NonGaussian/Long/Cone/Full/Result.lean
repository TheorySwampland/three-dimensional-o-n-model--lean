module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Compare

/-! The measure of the first mark is the law of the terminal vertex. The table of one grid gives both inequalities after the coefficient of the loops grows and the error parameter vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open Bridge Threshold State Long.Cone.Flow
open Bridge.Prediction (Shrink)
open Harmonic (Limit.Joint)
open Height.Wave (Space)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α : ℝ} {v : ℕ → ℕ} {M B : ℕ}
  {𝒰 : Filter ℕ} {S : ℕ → Arrival} {h₀ k : Measure Space} {f : Space → ℝ}
  {Y K R l s c₂ c₃ Y₀ X₀ X₁ X₂ X₃ : ℝ}

theorem Table.below (h : Table Y K R l s c₂ c₃ Y₀ X₀ X₁ X₂ X₃) (hs : 0 < s) (hK : 0 ≤ K) (hR : K ≤ R) :
    K ≤ Y + s*(1+13*R) := by
  have h₀ := abs_le.mp h.plain
  have h₁ := abs_le.mp h.one
  have h₂ := abs_le.mp h.two
  have h₃ := mul_le_mul_of_nonneg_right h.high hK
  have h₄ := mul_le_mul_of_nonneg_left hR hs.le
  linarith only [h.square,h₀.2,h₁.1,h₂.2,h₃,h₄]

theorem Table.above (h : Table Y K R l s c₂ c₃ Y₀ X₀ X₁ X₂ X₃) (hl : 1/2 ≤ l) (hs : 0 < s) (hs' : s ≤ 1)
    (hK : 0 ≤ K) (hR : K ≤ R) : Y ≤ K + 2*Real.exp (-(l/2))*R + s*(2+R*(300+80*l)) := by
  have hR₀ := hK.trans hR
  have h₀ := (abs_le.mp h.plain).1
  have hz := (abs_le.mp h.zero).2
  have h₁ := abs_le.mp h.one
  have h₂ := abs_le.mp h.two
  have h₃ := (abs_le.mp h.three).2
  have hE := Real.exp_pos (-(l/2))
  have hE₁ : Real.exp (-(l/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have a₂ := mul_le_mul_of_nonneg_right h.high hK
  have a₂' := mul_le_mul_of_nonneg_right h.low hK
  have a₃ := mul_le_mul_of_nonneg_right h.cubic hK
  have p₁ := mul_le_mul_of_nonneg_left (show X₁ ≤ K+3*s*R by linarith [h₁.2]) (show 0 ≤ 2+2*l by linarith)
  have p₂ := mul_le_mul_of_nonneg_left (show (1-s)*K-6*s*R ≤ 2*X₂ by linarith [h₂.1]) (show 0 ≤ 1+4*l by linarith)
  have p₃ := mul_le_mul_of_nonneg_left (show 6*X₃ ≤ (1+s)*K+18*s*R by linarith) (show 0 ≤ 2*l by linarith)
  have p₄ := mul_le_mul_of_nonneg_left (show X₀ ≤ K+s*R by linarith) hE.le
  have p₅ := mul_le_mul_of_nonneg_left (show X₀ ≤ K+s*R by linarith) hs.le
  have p₆ := mul_le_mul_of_nonneg_left (show X₁ ≤ K+3*s*R by linarith [h₁.2]) hs.le
  have q₁ := mul_le_mul_of_nonneg_left hR hs.le
  have q₂ := mul_le_mul_of_nonneg_left q₁ (show 0 ≤ l by linarith)
  have q₃ := mul_le_mul_of_nonneg_right hs' (mul_nonneg hs.le hR₀)
  have q₄ := mul_le_mul_of_nonneg_right hE₁ (mul_nonneg hs.le hR₀)
  have q₅ := mul_le_mul_of_nonneg_left hR hE.le
  have q₆ := mul_nonneg hs.le hR₀
  have q₇ := mul_nonneg (show 0 ≤ l by linarith) q₆
  nlinarith only [h.main,h₀,hz,h₁.1,h₂.2,a₂,a₂',a₃,p₁,p₂,p₃,p₄,p₅,p₆,q₁,q₂,q₃,q₄,q₅,q₆,q₇]

theorem unit_window (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (hα : 0 < α) (hB : Shrink ν B)
    (hM : B*16 ≤ M) [𝒰.NeBot] (h𝒰 : 𝒰 ≤ atTop) (hS : ∀ i, (S i).Ready M (v i)) (hE : Ended ν v 𝒰 S h₀)
    (hC : Carried ν v 𝒰 S (potential α (green ν v)) k) (hF : Free ν v 𝒰 (potential α (green ν v)) α)
    (hI : Inner ν v 𝒰 S (potential α (green ν v)) α) (hf : Window f 7) (hf' : ∀ x, f x ≤ 1) :
    ∫ x, f x ∂k = ∫ x, f x ∂h₀ := by
  have := hC.1
  let R := k.real Set.univ
  have hK : 0 ≤ ∫ x, f x ∂k := integral_nonneg hf.nonneg
  have hR : ∫ x, f x ∂k ≤ R := by
    refine (integral_mono (hf.integrable_measure k) (integrable_const 1) hf').trans_eq ?_
    rw [integral_const,smul_eq_mul,mul_one]
  have hR₀ : 0 ≤ R := hK.trans hR
  have ht {l s : ℝ} (hl : 1/2 ≤ l) (hs : 0 < s) (hs' : s ≤ 1) :=
    table h hη hη' hα hB hM h𝒰 hS hE hC hF hI hf hf' hl hs hs'
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_of_forall_pos_le_add fun ε hε => ?_)
  · have hA : 0 < 1+13*R := by positivity
    obtain ⟨_,_,_,_,_,_,_,hT⟩ := ht (l := 1) (s := min 1 (ε/(1+13*R))) (by norm_num) (by positivity) (min_le_left ..)
    refine (hT.below (by positivity) hK hR).trans (add_le_add_right ?_ _)
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) hA.le).trans_eq (div_mul_cancel₀ _ hA.ne')
  · obtain ⟨l,hl,he⟩ : ∃ l : ℝ, 1/2 ≤ l ∧ 2*Real.exp (-(l/2))*R ≤ ε/2 := by
      have hz : Tendsto (fun l : ℝ => 2*Real.exp (-(l/2))*R) atTop (𝓝 (2*0*R)) :=
        ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)).const_mul 2).mul_const R
      rw [mul_zero,zero_mul] at hz
      obtain ⟨l,hl,he⟩ := ((eventually_ge_atTop (1/2)).and (hz.eventually_le_const (half_pos hε))).exists
      exact ⟨l,hl,he⟩
    have hA : 0 < 2+R*(300+80*l) := by positivity
    obtain ⟨_,_,_,_,_,_,_,hT⟩ := ht (l := l) (s := min 1 (ε/2/(2+R*(300+80*l)))) hl (by positivity) (min_le_left ..)
    have hu := hT.above hl (by positivity) (min_le_left ..) hK hR
    have hb := (mul_le_mul_of_nonneg_right (min_le_right 1 (ε/2/(2+R*(300+80*l)))) hA.le).trans_eq
      (div_mul_cancel₀ _ hA.ne')
    linarith only [hu,hb,he]

/-- The first mark is read by the law of the terminal vertex. -/
theorem identify (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (hα : 0 < α) (hB : Shrink ν B)
    (hM : B*16 ≤ M) [𝒰.NeBot] (h𝒰 : 𝒰 ≤ atTop) (hS : ∀ i, (S i).Ready M (v i)) (hE : Ended ν v 𝒰 S h₀)
    (hC : Carried ν v 𝒰 S (potential α (green ν v)) k) (hF : Free ν v 𝒰 (potential α (green ν v)) α)
    (hI : Inner ν v 𝒰 S (potential α (green ν v)) α) (hf : Window f 7) :
    ∫ x, f x ∂k = ∫ x, f x ∂h₀ := by
  obtain ⟨C,hC₀,hc⟩ := hf.capped
  have hw := hf.mul_const (inv_nonneg.mpr hC₀.le)
  have he := unit_window h hη hη' hα hB hM h𝒰 hS hE hC hF hI hw fun x => by
    rw [inv_mul_le_iff₀ hC₀,mul_one]
    exact hc x
  rw [integral_const_mul,integral_const_mul] at he
  exact mul_left_cancel₀ (inv_ne_zero hC₀.ne') he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
