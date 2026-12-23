module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Compare

/-! Integrate the comparison over both ends. The error is a multiple of one fixed chain with the major window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close

open MeasureTheory
open Kernel (Space Green)
open State (Window smear plateau)
open Long.Cone.Flow (ordered)
open scoped ENNReal

variable {U f g w N φ : Space → ℝ} {K : Space → ℝ≥0∞} {n : ℕ} {h : Measure Space}
  {T : Finset Space} {χ : Space → Space → ℝ} {κ r s : ℝ}

theorem trace_measurable (hK : Measurable K) (hφ : Measurable φ) (hf : Measurable f) (n : ℕ) :
    Measurable fun p : Space × Space => up φ p.1 * link K (up φ) n p.1 p.2 * up f p.2 :=
  (((up_measurable hφ).comp measurable_fst).mul (link_measurable hK (up_measurable hφ) n)).mul
    ((up_measurable hf).comp measurable_snd)

theorem Dress.ordered_nonneg [IsFiniteMeasure h] (hU : Dress U K) (hφ : Window φ r)
    (hf : Window f s) (n : ℕ) : 0 ≤ Long.Cone.Flow.ordered U h (List.replicate (n+1) φ) f := by
  have hl := hU.steps hφ (hU.step hf lifts_one) n
  rw [List.replicate_succ,Flow.ordered,tail_eq]
  exact integral_nonneg fun x => mul_nonneg (hφ.nonneg x) (hl.nonneg x)

/-- The chain at the origin and the chains with frozen marks. -/
theorem Cells.compare [IsFiniteMeasure h] (hc : Cells f w g N n κ T χ) (hU : Dress U K)
    (hg : Continuous g) (hf : Window f 5) (hw : Window w 2) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1) :
    |∑ c ∈ T, ordered U h (List.replicate (n+1) (centred g w c)) (χ c) -
      ((State.step U w)^[n+1] (smear f h)) 0| ≤
        κ * 3^(n+1) * ordered U h (List.replicate (n+1) N) (plateau 6) := by
  have hK := hU.green.continuous.measurable
  have hw' := hw.continuous.measurable
  have hP := State.plateau_window 6
  have h₀ (b) : 0 ≤ g b := (hc.root b).1
  have hroot (b : Space) : up g b ^ (n+1) = up f b := by
    rw [up,up,← ENNReal.ofReal_pow (h₀ b),(hc.root b).2]
  let V := ((State.step U w)^[n+1] (smear f h)) 0
  let A := ∑ c ∈ T, ordered U h (List.replicate (n+1) (centred g w c)) (χ c)
  let B := ordered U h (List.replicate (n+1) N) (plateau 6)
  have hV : 0 ≤ V := (hU.steps hw (smear_lifts hf) (n+1)).nonneg 0
  have hn (c : Space) (hT : c ∈ T) := hU.ordered_nonneg (h := h) (hc.mark c hT) (hc.part c hT) n
  have hA : 0 ≤ A := Finset.sum_nonneg hn
  have hB : 0 ≤ B := hU.ordered_nonneg hc.major hP n
  let S (x b : Space) := ∑ c ∈ T,
    up (centred g w c) x * link K (up (centred g w c)) n x b * up (χ c) b
  let J (x b : Space) := up N x * link K (up N) n x b * up (plateau 6) b
  let k := ENNReal.ofReal κ * 3^(n+1)
  have hk : k = ENNReal.ofReal (κ * 3^(n+1)) := by
    rw [ENNReal.ofReal_mul hκ,ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
  have hc' (c : Space) : Measurable (centred g w c) :=
    measurable_const.mul (hw'.comp (measurable_id.sub measurable_const))
  have hSm : Measurable fun p : Space × Space => S p.1 p.2 :=
    Finset.measurable_sum _ fun c hT => trace_measurable hK (hc' c) (hc.part c hT).continuous.measurable n
  have hJm : Measurable fun p : Space × Space => J p.1 p.2 :=
    trace_measurable hK hc.major.continuous.measurable hP.continuous.measurable n
  have hTm := target_measurable (n := n) hK hg.measurable h₀ hw'
  have hx {F : Space × Space → ℝ≥0∞} (hF : Measurable F) (x : Space) :
      Measurable fun b => F (x,b) := hF.comp (measurable_const.prodMk measurable_id)
  have hV' : ENNReal.ofReal V = ∫⁻ x, (∫⁻ b, target K g w n x b) ∂h := by
    refine (hU.centered hw hf n hroot).trans (lintegral_congr fun x => lintegral_congr fun b => ?_)
    have hl := link_congr (K := K) (φ := up (centred g w b)) (ψ := fun y => up g b * up w (y-b))
      (fun y => ENNReal.ofReal_mul (h₀ _)) n x b
    rw [Pi.one_apply,mul_one,target,hl]
    exact congrArg (· * _) (ENNReal.ofReal_mul (h₀ b)).symm
  have hA' : ENNReal.ofReal A = ∫⁻ x, (∫⁻ b, S x b) ∂h := by
    rw [ENNReal.ofReal_sum_of_nonneg hn]
    have h₁ (x : Space) : (∫⁻ b, S x b) = ∑ c ∈ T, ∫⁻ b,
        up (centred g w c) x * link K (up (centred g w c)) n x b * up (χ c) b :=
      lintegral_finsetSum _ fun c hT =>
        hx (trace_measurable hK (hc' c) (hc.part c hT).continuous.measurable n) x
    simp_rw [h₁]
    rw [lintegral_finsetSum _ fun c hT =>
      (trace_measurable hK (hc' c) (hc.part c hT).continuous.measurable n).lintegral_prod_right']
    exact Finset.sum_congr rfl fun c hT => hU.ordered (hc.mark c hT) (hc.part c hT) n
  have hB' : ENNReal.ofReal B = ∫⁻ x, (∫⁻ b, J x b) ∂h := hU.ordered hc.major hP n
  have hsplit {F : Space × Space → ℝ≥0∞} (hF : Measurable F) :
      ∫⁻ x, (∫⁻ b, F (x,b) + k * J x b) ∂h =
        (∫⁻ x, (∫⁻ b, F (x,b)) ∂h) + k * ∫⁻ x, (∫⁻ b, J x b) ∂h := by
    have h₁ (x : Space) : (∫⁻ b, F (x,b) + k * J x b) = (∫⁻ b, F (x,b)) + k * ∫⁻ b, J x b := by
      rw [lintegral_add_left (hx hF x),lintegral_const_mul _ (hx hJm x)]
    simp_rw [h₁]
    rw [lintegral_add_left hF.lintegral_prod_right',lintegral_const_mul _ hJm.lintegral_prod_right']
  have hreal {a b : ℝ} (hb : 0 ≤ b)
      (he : ENNReal.ofReal a ≤ ENNReal.ofReal b + k * ENNReal.ofReal B) : a ≤ b + κ*3^(n+1)*B := by
    rw [hk,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add hb (by positivity)] at he
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he
  have hp (x b : Space) := hc.point hK hw' hκ hκ' x b
  have h₁ : A ≤ V + κ*3^(n+1)*B := hreal hV (by
    rw [hA',hV',hB',← hsplit hTm]
    exact lintegral_mono fun x => lintegral_mono fun b => (hp x b).1)
  have h₂ : V ≤ A + κ*3^(n+1)*B := hreal hA (by
    rw [hA',hV',hB',← hsplit hSm]
    exact lintegral_mono fun x => lintegral_mono fun b => (hp x b).2)
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close
end
