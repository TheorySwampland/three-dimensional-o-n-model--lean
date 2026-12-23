module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Lift

/-! Chains with equal marks in the notation of paths. The iterated potential at the origin of a smoothed endpoint law is the integral over both ends of a path whose marks are centred at its terminal point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close

open MeasureTheory
open Kernel (Space Green)
open State (Window smear chain)
open Long.Cone.Flow (ordered)
open scoped ENNReal

variable {U f g φ w : Space → ℝ} {K : Space → ℝ≥0∞} {r s : ℝ} {n : ℕ} {h : Measure Space}

/-- A path read by the endpoint law at its first mark and by a density at its end. -/
def along (K : Space → ℝ≥0∞) (h : Measure Space) (n : ℕ) (φ : Space → Space → ℝ≥0∞)
    (f : Space → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, (∫⁻ b, φ b x * link K (φ b) n x b * f b) ∂h

/-- Equal marks and a fixed terminal window. -/
theorem Dress.ordered [IsFiniteMeasure h] (hU : Dress U K) (hφ : Window φ r) (hf : Window f s)
    (n : ℕ) :
    ENNReal.ofReal (ordered U h (List.replicate (n+1) φ) f) =
      ∫⁻ x, (∫⁻ b, up φ x * link K (up φ) n x b * up f b) ∂h := by
  have hK := hU.green.continuous.measurable
  have hl := hU.steps hφ (hU.step hf lifts_one) n
  obtain ⟨A,hA,ha⟩ := Window.bounded hφ
  obtain ⟨C,hC⟩ := hl.bounded
  have hm := hφ.continuous.measurable.mul hl.measurable
  have hi : Integrable (fun x => φ x * ((State.step U φ)^[n] (State.step U f fun _ => 1)) x) h := by
    refine Integrable.of_bound hm.aestronglyMeasurable (A*C) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hφ.nonneg x) (hl.nonneg x))]
    exact mul_le_mul (ha x) (hC x) (hl.nonneg x) hA
  rw [List.replicate_succ,Flow.ordered,tail_eq,ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => mul_nonneg (hφ.nonneg x) (hl.nonneg x))]
  refine lintegral_congr fun x => ?_
  have hp := up_measurable hφ.continuous.measurable
  have hq : Measurable fun b => link K (up φ) n x b * up f b :=
    ((link_measurable hK hp n).comp (measurable_const.prodMk measurable_id)).mul
      (up_measurable hf.continuous.measurable)
  simp_rw [mul_assoc]
  rw [ENNReal.ofReal_mul (hφ.nonneg x),hl.read,lintegral_const_mul _ hq,
    link_read hK hp (up_measurable hf.continuous.measurable)]

theorem smear_lifts [IsFiniteMeasure h] (hf : Window f r) :
    Lifts (smear f h) fun y => ∫⁻ x, up f (x-y) ∂h := by
  obtain ⟨C,hC,hb⟩ := Window.bounded hf
  have hc (y : Space) : Measurable fun x => f (x-y) :=
    hf.continuous.measurable.comp (measurable_id.sub measurable_const)
  have hi (y : Space) : Integrable (fun x => f (x-y)) h :=
    Integrable.of_bound (hc y).aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hf.nonneg _)]; exact hb _)
  have he (y : Space) : ENNReal.ofReal (smear f h y) = ∫⁻ x, up f (x-y) ∂h :=
    ofReal_integral_eq_lintegral_ofReal (hi y) (ae_of_all _ fun x => hf.nonneg _)
  have hn (y : Space) : 0 ≤ smear f h y := integral_nonneg fun x => hf.nonneg _
  refine ⟨?_,hn,⟨C*h.real Set.univ,fun y => ?_⟩,he⟩
  · rw [show smear f h = fun y => (∫⁻ x, up f (x-y) ∂h).toReal from funext fun y => by
      rw [← he,ENNReal.toReal_ofReal (hn y)]]
    refine Measurable.ennreal_toReal ?_
    exact Measurable.lintegral_prod_right' (f := fun p : Space × Space => up f (p.2-p.1))
      ((up_measurable hf.continuous.measurable).comp (measurable_snd.sub measurable_fst))
  · refine (integral_mono (hi y) (integrable_const C) fun x => hb _).trans_eq ?_
    rw [integral_const,smul_eq_mul,mul_comm]

/-- The chain at the origin as a path with centred marks. -/
theorem Dress.centered [IsFiniteMeasure h] (hU : Dress U K) (hw : Window w r) (hf : Window f s) (n : ℕ)
    (hn : ∀ b, up g b ^ (n+1) = up f b) :
    ENNReal.ofReal (((State.step U w)^[n+1] (smear f h)) 0) =
      along K h n (fun b x => up g b * up w (x-b)) 1 := by
  have hK := hU.green.continuous.measurable
  have hw' := up_measurable hw.continuous.measurable
  have hf' := up_measurable hf.continuous.measurable
  have hp := pulse_measurable hK hw' n
  have hs := smear_lifts (h := h) hf
  have hm : Measurable fun y => ∫⁻ x, up f (x-y) ∂h := hs.up_eq ▸ up_measurable hs.measurable
  rw [(hU.steps hw hs (n+1)).read,← pulse_read hU.green hw' hm]
  have hq : Measurable fun z => up w z * pulse K (up w) n z := hw'.mul hp
  have h₁ (z : Space) : (∫⁻ x, up f (x-z) ∂h) * (up w z * pulse K (up w) n z) =
      ∫⁻ x, up f (x-z) * (up w z * pulse K (up w) n z) ∂h :=
    (lintegral_mul_const _ (hf'.comp (measurable_id.sub measurable_const))).symm
  simp_rw [h₁]
  rw [lintegral_lintegral_swap ((hf'.comp (measurable_snd.sub measurable_fst)).mul
    (hq.comp measurable_fst)).aemeasurable,along]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_sub_left_eq_self (fun z => up f (x-z) * (up w z * pulse K (up w) n z)) x]
  refine lintegral_congr fun b => ?_
  rw [link_center hK hw',sub_sub_cancel,← hn b,Pi.one_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close
end
