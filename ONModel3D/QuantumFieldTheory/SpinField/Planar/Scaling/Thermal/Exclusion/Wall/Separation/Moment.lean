module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Taylor

/-! Moment convergence against the original nonnegative source can
replace the Fourier readings. Each accuracy uses two fixed orders in
the limiting law and only finitely many lattice moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Taylor

open Filter MeasureTheory
open UniqueCFT (hasSum_characteristic_of_integrable_exp_abs)
open scoped Topology

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {l : Filter ι} {P : Measure Ω} {X : Ω → ℝ}

def series (m : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range (size n), (m k : ℂ) * Complex.I^k / k.factorial

def loss (m : ℕ → ℝ) (n : ℕ) := 2 ^ size n * m (size n) / (size n).factorial

def moment (P : Measure Ω) (X : Ω → ℝ) (k : ℕ) := ∫ ω, X ω ^ k ∂P

theorem integral_bound [IsFiniteMeasure P] (hm : Measurable X)
    (hi : ∀ k : ℕ, Integrable (fun ω => X ω ^ k) P) (n : ℕ) :
    dist (∫ ω, Complex.exp ((X ω : ℂ) * Complex.I) ∂P) (series (moment P X) n) ≤
      loss (moment P X) n := by
  have he : Integrable (fun ω => Complex.exp ((X ω : ℂ) * Complex.I)) P :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  let F := fun k : ℕ => fun ω => (X ω : ℂ)^k * Complex.I^k / k.factorial
  have hf (k : ℕ) (_ : k ∈ Finset.range (size n)) : Integrable (F k) P := by
    simp only [F, ← Complex.ofReal_pow]
    exact ((hi k).ofReal.mul_const (Complex.I^k)).div_const (k.factorial : ℂ)
  have hp : (∫ ω, expansion (X ω) n ∂P) = series (moment P X) n := by
    change (∫ ω, ∑ k ∈ Finset.range (size n), F k ω ∂P) = _
    rw [integral_finsetSum _ hf]
    simp only [F,series,moment,integral_div,integral_mul_const,← Complex.ofReal_pow,
      integral_complex_ofReal]
  have hq : (∫ ω, error (X ω) n ∂P) = loss (moment P X) n := by
    simp only [error,mul_pow,integral_div,integral_const_mul,loss,moment]
  have hq' : Integrable (fun ω => error (X ω) n) P := by
    simp only [error,mul_pow]
    exact ((hi _).const_mul _).div_const _
  have hs : Integrable (fun ω => expansion (X ω) n) P := integrable_finsetSum _ hf
  rw [dist_eq_norm,← hp,← hq,← integral_sub he hs]
  exact norm_integral_le_of_norm_le hq' (.of_forall fun ω => bound (X ω) n)

private theorem size_large : Tendsto size atTop atTop := by
  refine tendsto_atTop_mono (f := id) (fun n => ?_) tendsto_id
  unfold size degree
  simp only [id_eq]
  omega

theorem series_limit (hm : Measurable X) (he : Integrable (fun ω => Real.exp |X ω|) P) :
    Tendsto (series (moment P X)) atTop (𝓝 (∫ ω, Complex.exp ((X ω : ℂ) * Complex.I) ∂P)) :=
  (hasSum_characteristic_of_integrable_exp_abs hm he).tendsto_sum_nat.comp size_large

theorem loss_limit (hm : Measurable X) (he : Integrable (fun ω => Real.exp |2 * X ω|) P) :
    Tendsto (loss (moment P X)) atTop (𝓝 0) := by
  have hs := hasSum_characteristic_of_integrable_exp_abs (measurable_const.mul hm) he
  have ht := (hs.summable.tendsto_atTop_zero.comp size_large).norm
  rw [norm_zero] at ht
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine ht.congr fun i => ?_
  simp only [Function.comp_apply,norm_div,norm_mul,norm_pow,Complex.norm_I,one_pow,
    Complex.norm_natCast,mul_one,Complex.norm_real,Real.norm_eq_abs,Pi.mul_apply,mul_pow,integral_const_mul,
    loss,moment,abs_div,Nat.abs_cast,abs_mul,abs_pow]

private theorem series_tendsto {m : ι → ℕ → ℝ} {M : ℕ → ℝ}
    (h : ∀ k, Tendsto (fun i => m i k) l (𝓝 (M k))) (n : ℕ) :
    Tendsto (fun i => series (m i) n) l (𝓝 (series M n)) := by
  unfold series
  apply tendsto_finsetSum
  intro k _
  exact (((Complex.continuous_ofReal.tendsto _).comp (h k)).mul_const _).div_const _

variable {ν : ι → Measure Ω} [∀ i, IsFiniteMeasure (ν i)]
  {μ : Measure Ω'} {Y : Ω' → ℝ} {Z : ι → Ω → ℝ}

private theorem converge
    (hf : Tendsto (series (moment μ Y)) atTop (𝓝 (∫ ω, Complex.exp ((Y ω : ℂ) * Complex.I) ∂μ)))
    (hg : Tendsto (loss (moment μ Y)) atTop (𝓝 0))
    (hz : ∀ i, Measurable (Z i))
    (hi : ∀ i (k : ℕ), Integrable (fun ω => Z i ω ^ k) (ν i))
    (h : ∀ k, Tendsto (fun i => moment (ν i) (Z i) k) l (𝓝 (moment μ Y k))) :
    Tendsto (fun i => ∫ ω, Complex.exp ((Z i ω : ℂ) * Complex.I) ∂ν i)
      l (𝓝 (∫ ω, Complex.exp ((Y ω : ℂ) * Complex.I) ∂μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < ε / 3 := by positivity
  obtain ⟨n,ha,hb⟩ := ((Metric.tendsto_nhds.mp hf _ hd).and
    (hg.eventually (gt_mem_nhds hd))).exists
  have hl : Tendsto (fun i => loss (moment (ν i) (Z i)) n) l (𝓝 (loss (moment μ Y) n)) :=
    ((h (size n)).const_mul _).div_const _
  have ht := series_tendsto (m := fun i => moment (ν i) (Z i)) h n
  filter_upwards [Metric.tendsto_nhds.mp ht _ hd,hl.eventually (gt_mem_nhds hb)] with i hc hd'
  have hd'' := (integral_bound (hz i) (hi i) n).trans_lt hd'
  refine (dist_triangle4 _ (series (moment (ν i) (Z i)) n) (series (moment μ Y) n) _).trans_lt ?_
  linarith only [ha,hc,hd'']

/-- Convergence of all fixed powers suffices if one even-order
remainder tends to zero for the target law. -/
theorem characteristic_of_loss [IsFiniteMeasure μ]
    (hy : Measurable Y) (hi' : ∀ k : ℕ, Integrable (fun ω => Y ω ^ k) μ)
    (hg : Tendsto (loss (moment μ Y)) atTop (𝓝 0))
    (hz : ∀ i, Measurable (Z i))
    (hi : ∀ i (k : ℕ), Integrable (fun ω => Z i ω ^ k) (ν i))
    (h : ∀ k, Tendsto (fun i => moment (ν i) (Z i) k) l (𝓝 (moment μ Y k))) :
    Tendsto (fun i => ∫ ω, Complex.exp ((Z i ω : ℂ) * Complex.I) ∂ν i)
      l (𝓝 (∫ ω, Complex.exp ((Y ω : ℂ) * Complex.I) ∂μ)) := by
  refine converge ?_ hg hz hi h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hg.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_comm]
  exact (integral_bound hy hi' n).trans_lt hn

/-- No simultaneous moment bound is needed on the lattice side. -/
theorem characteristic
    (hy : Measurable Y) (he : ∀ t : ℝ, Integrable (fun ω => Real.exp |t * Y ω|) μ)
    (hz : ∀ i, Measurable (Z i))
    (hi : ∀ i (k : ℕ), Integrable (fun ω => Z i ω ^ k) (ν i))
    (h : ∀ k, Tendsto (fun i => moment (ν i) (Z i) k) l (𝓝 (moment μ Y k))) :
    Tendsto (fun i => ∫ ω, Complex.exp ((Z i ω : ℂ) * Complex.I) ∂ν i)
      l (𝓝 (∫ ω, Complex.exp ((Y ω : ℂ) * Complex.I) ∂μ)) :=
  converge (series_limit hy (by simpa using he 1)) (loss_limit hy (he 2)) hz hi h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Taylor
