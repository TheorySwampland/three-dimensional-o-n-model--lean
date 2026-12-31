module

public import ONModel3D.StatisticalMechanics.Cylinder.Pole.Secant
public import ONModel3D.StatisticalMechanics.Cylinder.Pole.Symbol
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Smooth.Dirichlet

/-! The second moment controls the secants from the constant mode.
Only the upper quadratic bound on the loss of the Fourier series is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole

open Filter MeasureTheory Stiffness
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

private theorem int_cos_le (n : ℤ) (r : ℝ) :
    1 - Real.cos (r * n) ≤ (1 - Real.cos r) * (n : ℝ) ^ 2 := by
  have h := PhaseDiagram.Decay.Triangle.Smooth.one_sub_cos_mul_le n.natAbs (r / 2)
  rw [mul_div_cancel₀ _ two_ne_zero,Nat.cast_natAbs,Int.cast_abs,sq_abs,mul_comm ((n : ℝ) ^ 2)] at h
  rw [mul_comm r]
  rcases le_total 0 (n : ℝ) with h0|h0
  · rwa [abs_of_nonneg h0] at h
  · rwa [abs_of_nonpos h0,neg_mul,Real.cos_neg] at h

variable {K : Site → ℝ}

/-- The second moment bounds the difference from the zero mode along the second axis. -/
theorem loss_le (hK : Summable K) (hp : ∀ x, 0 ≤ K x)
    (hm : Summable fun x : Site => (x 1 : ℝ) ^ 2 * K x) (r : ℝ) :
    (transform K 0).re - (transform K ![0,r,0]).re ≤
      (1 - Real.cos r) * ∑' x : Site, (x 1 : ℝ) ^ 2 * K x := by
  have hs : Summable fun x : Site => K x * Real.cos (r * (x 1 : ℝ)) := by
    refine Summable.of_norm_bounded hK fun x => ?_
    rw [norm_mul,Real.norm_of_nonneg (hp x)]
    exact mul_le_of_le_one_right (hp x) (Real.abs_cos_le_one _)
  rw [transform_zero hK,transform_re hK]
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    zero_mul,zero_add,add_zero]
  rw [← hK.tsum_sub hs,← tsum_mul_left]
  refine (hK.sub hs).tsum_le_tsum (fun x => ?_) (hm.mul_left _)
  linarith only [mul_le_mul_of_nonneg_right (int_cos_le (x 1) r) (hp x)]

theorem gap_pos {s : ℝ} (hs : 0 < s) (hπ : s < Real.pi) : 0 < 1 - Real.cos s := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le hs
  rw [Real.cos_zero] at h
  exact sub_pos.mpr h

private theorem secant_slope {q q' H s b : ℝ} {f : ℝ → ℝ} (hs : 0 < s) (hπ : s < Real.pi)
    (hl : ∀ r, q - f r ≤ (1 - Real.cos r) * H)
    (hc : ∀ r t, |r| < Real.pi → 0 ≤ t → 1 - Real.cos r = t * (1 - Real.cos s) →
      (1 - t) * f r ≤ (1 - t * b) ^ 2 * q + t * (1 - t) * b ^ 2 * q') :
    (2 * b - 1) * q - b ^ 2 * q' ≤ (1 - Real.cos s) * H := by
  let D := 1 - Real.cos s
  have hD : 0 < D := gap_pos hs hπ
  let u (r : ℝ) := (1 - Real.cos r) / D
  let g (r : ℝ) := (2 * b - 1 - u r * b ^ 2) * q -
    (1 - u r) * b ^ 2 * q' - (1 - u r) * D * H
  have hg : Continuous g := by unfold g u; fun_prop
  have hg0 : g 0 ≤ 0 := by
    refine le_of_tendsto ((hg.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [Ioo_mem_nhdsGT hs] with r ⟨hr,hrs⟩
    have hp : 0 < u r := div_pos (gap_pos hr (hrs.trans hπ)) hD
    have he : 1 - Real.cos r = u r * D := (div_mul_cancel₀ _ hD.ne').symm
    have hv : u r ≤ 1 := (div_le_one hD).mpr
      (sub_le_sub_left (Real.cos_le_cos_of_nonneg_of_le_pi hr.le hπ.le hrs.le) _)
    have h1 := hl r
    rw [he] at h1
    have h2 := hc r (u r) (by rw [abs_of_pos hr]; exact hrs.trans hπ) hp.le he
    refine nonpos_of_mul_nonpos_right ?_ hp
    unfold g
    linarith only [h2,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hv)]
  simp only [g,u,Real.cos_zero,sub_self,zero_div,zero_mul,sub_zero,one_mul] at hg0
  exact sub_nonpos.mp hg0

/-- The lower bound on the moment is a quadratic function of a free trial value. -/
theorem moment_lower {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {a : SpinSpace N}
    (hr : IsReflectionPositiveState ν.toMeasure) (h : spinKernel ν a a = K)
    (hK : Summable K) (hp : ∀ x, 0 ≤ K x)
    (hm : Summable fun x : Site => (x 1 : ℝ) ^ 2 * K x)
    {s : ℝ} (hs : 0 < s) (hπ : s < Real.pi) (b : ℝ) :
    (2 * b - 1) * (transform K 0).re - b ^ 2 * (transform K ![0,s,0]).re ≤
      (1 - Real.cos s) * ∑' x : Site, (x 1 : ℝ) ^ 2 * K x := by
  refine secant_slope hs hπ (loss_le hK hp hm) fun _ _ hr' ht ha => ?_
  exact spin_chord (a := a) hr (by rw [h]; exact symbol hK) (continuous_transform hK) hr'
    (by rwa [abs_of_pos hs]) ht ha b

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole
end
