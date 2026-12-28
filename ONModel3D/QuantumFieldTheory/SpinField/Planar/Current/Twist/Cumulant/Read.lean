module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cumulant.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Line
public import ONModel3D.StatisticalMechanics.LeeYang.Taylor
public import ONModel3D.StatisticalMechanics.LeeYang.Pressure
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.ConvexLimit

/-! Directional derivatives on the shifted line read all moments
of the tilted spin observable along the same approximating sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cumulant

open Filter MeasureTheory MvPolynomial StatisticalMechanics.LeeYang
open NonGaussian.LeeYang (splits_beam)
open NonGaussian.LeeYang.Truncation (read)
open StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum (read_line)
open scoped Topology

variable {V : Type} [Fintype V] {N : ℕ+} {i : Fin N}
  {H : (V → Spin N) → ℝ} {x : Axis V N → ℝ}
  {P : ℕ → MvPolynomial (Axis V N) ℝ} {M : ℝ} {f : V → ℝ}

private theorem shifted (hr : Reads i x P (fun σ => (Real.exp (H σ) : ℂ)) M)
    (f : V → ℝ) (n : ℕ) :
    Tendsto (fun m => Complex.I ^ n *
      read (Polynomial.derivative^[n] (affineLineRestriction x (beam f i) (P m))) Complex.I)
      atTop (𝓝 ((∫ σ, projection f i σ ^ n * Real.exp (H σ + projection f i σ)
        ∂prior V N : ℝ) : ℂ)) := by
  have hd (m : ℕ) : Polynomial.derivative^[n] (affineLineRestriction x (beam f i) (P m)) =
      affineLineRestriction x (beam f i) ((dir (beam f i))^[n] (P m)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,derivative_line,Function.iterate_succ_apply']
  have h := hr.iterate_dir (beam_none f i) n
  have hu := (h.uniform (beam_none f i) zero_le_one).tendsto_at (x := Complex.I) (by simp)
  simp only [hd,read_line]
  refine (hu.const_mul (Complex.I ^ n)).trans (le_of_eq (congrArg 𝓝 ?_))
  rw [← integral_const_mul,← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he : Complex.I * signal i (beam f i) σ = projection f i σ := by
    rw [signal_projection,phase,ite_eq_left rfl,← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
  dsimp only
  rw [he,mul_left_comm _ (Complex.exp _),← mul_assoc (Complex.I ^ n),← mul_pow,he]
  simp only [Real.exp_add,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_pow]
  ring

/-- Positive profiles may also vanish on any set of sites. -/
theorem approximation (ha : Admits i H) (hf : ∀ x, 0 ≤ f x) :
    ∃ p : ℕ → Polynomial ℝ, (∀ᶠ m in atTop, (p m).Splits ∧ read (p m) Complex.I ≠ 0) ∧
      ∀ n : ℕ, Tendsto (fun m => jet (p m) n) atTop
        (𝓝 (mean (fun σ => H σ + projection f i σ) (fun σ => projection f i σ ^ n) : ℂ)) := by
  obtain ⟨hc,x,P,M,r,_,hs,hr⟩ := ha
  let p (m : ℕ) := affineLineRestriction x (beam f i) (P m)
  let K (σ : V → Spin N) := H σ + projection f i σ + r
  have hK : Continuous K := (hc.add (continuous_projection f i)).add_const r
  have hpos : (partition K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (partition_pos hK).ne'
  have h0 : Tendsto (fun m => read (p m) Complex.I) atTop (𝓝 (partition K : ℂ)) := by
    simpa only [pow_zero,one_mul,Function.iterate_zero_apply,p,partition,K,
      add_right_comm (H _) r] using shifted hr f 0
  refine ⟨p,?_,fun n => ?_⟩
  · filter_upwards [eventually_gt_atTop 0,h0.eventually_ne hpos] with m hm hn
    exact ⟨splits_beam hs hf x hm,hn⟩
  rw [← mean_add_const _ _ r,mean,Complex.ofReal_div]
  simpa only [jet,p,K,add_right_comm (H _) r] using! (shifted hr f n).div h0 hpos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cumulant
end
