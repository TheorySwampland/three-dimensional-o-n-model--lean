module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Difference
import Mathlib.Tactic.Linarith

/-! A translated copy with all weights reversed gives a positive
second difference. Its limit keeps positivity on a smaller interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

variable {f : ℂ → ℂ} {ι : Type} [Fintype ι]

theorem double_sum (g : ℝ → ℂ) (c x : ι → ℝ) (t : ℝ) :
    let b := Sum.elim c (-c)
    let y := Sum.elim x (fun i => x i+t)
    (∑ i, ∑ j, b i * b j * (g (y i-y j)).re) =
      ∑ i, ∑ j, c i * c j * (2*(g (x i-x j)).re -
        (g (x i-x j+t)).re - (g (x i-x j-t)).re) := by
  dsimp only
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [add_sub_add_right_eq_sub,show x i+t-x j = x i-x j+t by ring,
    show x i-(x j+t) = x i-x j-t by ring]
  ring

theorem real_difference (x : ℝ) (h : AnalyticAt ℂ f (x:ℂ)) :
    Tendsto (fun t : ℝ => (2*(f x).re - (f ↑(x+t)).re - (f ↑(x-t)).re) / t^2)
      (𝓝[>] 0) (𝓝 (-deriv (deriv f) x).re) := by
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (difference h)
  refine ht.congr fun t => ?_
  simp [← Complex.ofReal_pow,Complex.div_ofReal_re,Complex.mul_re]

theorem LocalPositive.second (h : LocalPositive (fun x : ℝ => f x))
    (hf : ∀ x : ℝ, |x| < 1 → AnalyticAt ℂ f (x:ℂ)) :
    LocalPositive (fun x => -deriv (deriv f) x) := by
  obtain ⟨δ,hδ,hh⟩ := h
  have hd := lt_min hδ zero_lt_one
  refine ⟨min δ 1/2,half_pos hd,?_⟩
  intro ι _ c x hx
  have he (i j : ι) : |x i-x j| < 1 := by
    refine (abs_sub ..).trans_lt ?_
    linarith only [hx i,hx j,min_le_right δ 1]
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ =>
      (real_difference _ (hf _ (he i j))).const_mul (c i*c j)
  refine ge_of_tendsto ht ?_
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), |t| < min δ 1/2 := by
    exact (continuous_abs.tendsto' 0 0 (abs_zero)).mono_left nhdsWithin_le_nhds |>.eventually
      (gt_mem_nhds (half_pos hd))
  filter_upwards [hl] with t hv
  let b : ι ⊕ ι → ℝ := Sum.elim c (-c)
  let y : ι ⊕ ι → ℝ := Sum.elim x (fun i => x i+t)
  have hu := hh _ b y (by
    rintro (i | i)
    · exact (hx i).trans_le ((half_le_self hd.le).trans (min_le_left _ _))
    · refine (abs_add_le _ _).trans_lt ?_
      linarith only [hx i,hv,min_le_left δ 1])
  rw [show (∑ i, ∑ j, b i * b j * (f ↑(y i-y j)).re) = _ from
    double_sum (fun x => f x) c x t] at hu
  simp only [← mul_div_assoc,← Finset.sum_div]
  exact div_nonneg hu (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
