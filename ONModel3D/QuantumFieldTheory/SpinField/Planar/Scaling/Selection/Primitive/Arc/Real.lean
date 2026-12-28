module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Arc.Pairing

/-! Real projection of a complex convergent solution of the linear
coefficient equations. Only factors with real coefficients are moved
through the projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open MvPowerSeries UniqueCFT.Rigidity UniqueCFT.Rigidity.Arc UniqueCFT.Rigidity.Approx
open scoped Topology

variable {ι κ : Type}

/-- Take the real part of each coefficient and embed back into the
complex series ring. -/
def realSeries : MvPowerSeries ι ℂ →+ MvPowerSeries ι ℂ where
  toFun p d := ((coeff d p).re : ℂ)
  map_zero' := by ext d; simp; rfl
  map_add' p q := by ext d; simp; rfl

theorem coeff_realSeries (p : MvPowerSeries ι ℂ) (d : ι →₀ ℕ) :
    coeff d (realSeries p) = ((coeff d p).re : ℂ) := rfl

theorem constant_realSeries (p : MvPowerSeries ι ℂ) :
    constantCoeff (realSeries p) = ((constantCoeff p).re : ℂ) := rfl

theorem realSeries_mul (p q : MvPowerSeries ι ℂ) (hq : ∀ d, (coeff d q).im = 0) :
    realSeries (p*q) = realSeries p * q := by
  classical
  ext d
  rw [coeff_realSeries,coeff_mul,coeff_mul,Complex.re_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_realSeries]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hq]

theorem conv_realSeries {p : MvPowerSeries ι ℂ} (hp : Conv p) : Conv (realSeries p) := by
  obtain ⟨r,hr,A,hb⟩ := hp
  refine ⟨r,hr,A,fun t => le_trans (Finset.sum_le_sum ?_) (hb t)⟩
  intro d _
  rw [coeff_realSeries,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (pow_nonneg hr.le _)

variable [Fintype ι] [DecidableEq ι]

theorem coeff_scalar_im (f : (ι → ℝ) → ℝ) (d : ι →₀ ℕ) :
    (coeff d (scalar f)).im = 0 := by
  rw [scalar,coeff_map]
  exact Complex.ofReal_im _

theorem realSeries_eval {p : MvPowerSeries ι ℂ} (hp : Conv p) :
    ∃ u : (ι → ℝ) → ℝ, AnalyticAt ℝ u 0 ∧ scalar u = realSeries p := by
  let u (x : ι → ℝ) := (Approx.eval p x).re
  have hu : AnalyticAt ℝ u 0 := (Complex.reCLM.analyticAt _).comp hp.analytic
  refine ⟨u,hu,Conv.eval_injective (conv_taylor hu) (conv_realSeries hp) ?_⟩
  filter_upwards [eval_taylor hu,hp.hasSum] with x hx hs
  rw [scalar,hx]
  unfold u Approx.eval
  rw [Complex.re_tsum hs.summable,Complex.ofReal_tsum]
  apply tsum_congr
  intro d
  have hm : (∏ i, (x i : ℂ)^d i) = ((∏ i, x i ^ d i : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp only [Complex.ofReal_pow]
  rw [coeff_realSeries,hm]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_mul]

variable [Fintype κ] {h : κ → (ι → ℝ) → ℝ}

theorem realSeries_mem {p : MvPowerSeries ι ℂ}
    (hp : p ∈ Ideal.span (Set.range fun k => scalar (h k))) :
    realSeries p ∈ Ideal.span (Set.range fun k => scalar (h k)) := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hp
  rw [← ha,map_sum]
  apply Ideal.sum_mem
  intro k _
  rw [smul_eq_mul,realSeries_mul _ _ (coeff_scalar_im (h k))]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self k))

theorem realSeries_skew (B : ι → ι → ℝ) (V : ι → κ → MvPowerSeries ι ℂ)
    (i j : ι) :
    realSeries (skewDerivative (fun i k => ∑ l, C (B i l : ℂ) * V l k)
      (fun k => scalar (h k)) i j) =
      skewDerivative (fun i k => ∑ l, C (B i l : ℂ) * realSeries (V l k))
        (fun k => scalar (h k)) i j := by
  have hd (j : ι) (k : κ) (d : ι →₀ ℕ) : (coeff d (pderiv j (scalar (h k)))).im = 0 := by
    simp [coeff_pderiv,Complex.mul_im,coeff_scalar_im]
  have hc (i l : ι) (d : ι →₀ ℕ) : (coeff d (C (B i l : ℂ))).im = 0 := by
    rw [coeff_C]
    split <;> simp
  have he (i j : ι) (k : κ) : realSeries ((∑ l, C (B i l : ℂ) * V l k) *
      pderiv j (scalar (h k))) =
      (∑ l, C (B i l : ℂ) * realSeries (V l k)) * pderiv j (scalar (h k)) := by
    rw [realSeries_mul _ _ (hd j k),map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm,realSeries_mul _ _ (hc i l),mul_comm]
  simp only [skewDerivative,map_sub,map_sum,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
