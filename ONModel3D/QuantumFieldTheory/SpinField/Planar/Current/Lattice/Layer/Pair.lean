module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Sum

/-!
# The conditional covariance of two exponentials on a finite graph

Two planar fields live outside an observed set. The average of the
absolute conditional covariance of their exponentials is bounded by the
ordinary paths between the fields that avoid the set, up to a small
multiple of an exponential moment.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram Set
open StatisticalMechanics.LeeYang (prior)
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian.Bridge (vacuum vacuum_pos)
open NonGaussian.Bridge.Prediction
open NonGaussian.Bridge.Chain (variance variance_nonneg)
open NonGaussian.Bridge.Chain.Lattice (variance_window variance_smul)
open Cumulant
open scoped Topology ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (g : NonGaussian.Bridge.Graph I E) (S : Finset I) (h k : I → Fin 2 → ℝ)

/-- The constant of the covariance bound. -/
def cost : ℝ := 4 * Real.exp (5184 * variance g (size h + size k) 1)

/-- The conditional covariance with the partition function as a weight. -/
def defect (ξ : I → Spin 2) : ℝ :=
  fixedMoment g S ξ (fun σ => Real.exp (plane h σ) * Real.exp (plane k σ)) -
    mean g S (fun σ => Real.exp (plane h σ)) ξ *
      fixedMoment g S ξ fun σ => Real.exp (plane k σ)

theorem defect_cont : Continuous (defect g S h k) := by
  have hh := Real.continuous_exp.comp (plane_cont h)
  have hk := Real.continuous_exp.comp (plane_cont k)
  exact (moment_cont g S (hh.mul hk)).sub ((mean_cont g S hh).mul (moment_cont g S hk))

theorem scaled_partition {c : ℝ} (hc : |c| = 36) :
    (∫ σ, Real.exp (c * plane h σ) * density g 1 σ ∂prior I 2) ≤
      vacuum g 1 * (2 * Real.exp (5184 * variance g (size h) 1)) := by
  have hp := partition_field_le g (c • h) (le_refl (1 : I → ℝ))
  have hs : size (c • h) = (36 : ℝ) • size h := by
    funext i
    simp only [size, Pi.smul_apply, smul_eq_mul, abs_mul, hc, Finset.mul_sum]
  have he (σ : I → Spin 2) : field (c • h) 1 σ = c * plane h σ := by
    rw [field_one]
    simp only [plane, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [hs, variance_smul] at hp
  simp only [he] at hp
  refine le_trans (le_of_eq ?_) (hp.trans (le_of_eq ?_))
  · exact integral_congr_ae (.of_forall fun σ => mul_comm _ _)
  · ring_nf

/-- The exponential moment of both fields. -/
theorem price : (∫ σ, Real.exp (18 * (|plane h σ| + |plane k σ|)) * density g 1 σ ∂prior I 2) ≤
    vacuum g 1 * cost g h k := by
  have hd := density_one g
  have hV := vacuum_pos g 1
  let F (f : I → Fin 2 → ℝ) (c : ℝ) (σ : I → Spin 2) : ℝ :=
    Real.exp (c * plane f σ) * density g 1 σ
  have hc (f : I → Fin 2 → ℝ) (c : ℝ) : Integrable (F f c) (prior I 2) :=
    ((Real.continuous_exp.comp (continuous_const.mul (plane_cont f))).mul
      hd).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb (f : I → Fin 2 → ℝ) (hf : size f ≤ size h + size k) {c : ℝ} (h₀ : |c| = 36) :
      (∫ σ, F f c σ ∂prior I 2) ≤ vacuum g 1 * (cost g h k / 2) := by
    refine (scaled_partition g f h₀).trans (mul_le_mul_of_nonneg_left ?_ hV.le)
    have hw := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (variance_window g (size_nonneg f) hf 1) (by norm_num : (0 : ℝ) ≤ 5184))
    rw [cost]
    linarith
  have hh : size h ≤ size h + size k := le_add_of_nonneg_right (size_nonneg k)
  have hk : size k ≤ size h + size k := le_add_of_nonneg_left (size_nonneg h)
  have b₁ := hb h hh (c := 36) (by norm_num)
  have b₂ := hb h hh (c := -36) (by norm_num)
  have b₃ := hb k hk (c := 36) (by norm_num)
  have b₄ := hb k hk (c := -36) (by norm_num)
  have e₁ := integral_add (hc h 36) (hc h (-36))
  have e₂ := integral_add (hc k 36) (hc k (-36))
  have e₃ := integral_add (f := fun σ => F h 36 σ + F h (-36) σ)
    (g := fun σ => F k 36 σ + F k (-36) σ)
    ((hc h 36).add (hc h (-36))) ((hc k 36).add (hc k (-36)))
  have hm := integral_mono_of_nonneg (μ := prior I 2)
    (f := fun σ => Real.exp (18 * (|plane h σ| + |plane k σ|)) * density g 1 σ)
    (g := fun σ => 1 / 2 * (F h 36 σ + F h (-36) σ + (F k 36 σ + F k (-36) σ)))
    (.of_forall fun σ => mul_nonneg (Real.exp_pos _).le (density_pos g 1 σ).le)
    ((((hc h 36).add (hc h (-36))).add ((hc k 36).add (hc k (-36)))).const_mul (1 / 2 : ℝ))
    (.of_forall fun σ => ?_)
  · rw [integral_const_mul, e₃, e₁, e₂] at hm
    linarith
  · have ha (x : ℝ) : Real.exp (36 * |x|) ≤ Real.exp (36 * x) + Real.exp (-36 * x) := by
      rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩
      · rw [hx]
        linarith [Real.exp_pos (-36 * x)]
      · rw [hx, mul_neg, ← neg_mul]
        linarith [Real.exp_pos (36 * x)]
    have hy (x y : ℝ) : Real.exp (18 * (x + y)) ≤
        1 / 2 * (Real.exp (36 * x) + Real.exp (36 * y)) := by
      have h₁ : Real.exp (18 * x) ^ 2 = Real.exp (36 * x) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      have h₂ : Real.exp (18 * y) ^ 2 = Real.exp (36 * y) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [mul_add, Real.exp_add, ← h₁, ← h₂]
      nlinarith [sq_nonneg (Real.exp (18 * x) - Real.exp (18 * y))]
    have hz := (hy |plane h σ| |plane k σ|).trans (mul_le_mul_of_nonneg_left
      (add_le_add (ha (plane h σ)) (ha (plane k σ))) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    refine (mul_le_mul_of_nonneg_right hz (density_pos g 1 σ).le).trans (le_of_eq ?_)
    simp only [F]
    ring

/-- The bound for fixed observed spins. -/
theorem defect_le (ξ : I → Spin 2) {s : ℝ} (hs : 0 < s) :
    |defect g S h k ξ| ≤
      s * fixedMoment g S ξ (fun σ => Real.exp (18 * (|plane h σ| + |plane k σ|))) +
        1 / (2 * s) * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, |joint g S h k ξ u v| := by
  let W := fixedVacuum g S ξ 1
  have hW : 0 < W := fixed_pos g S ξ 1
  let H (η : I → Spin 2) := plane h (splice S η ξ)
  let K (η : I → Spin 2) := plane k (splice S η ξ)
  let ρ := law g S ξ
  have hH : Tame H := tame S (plane_cont h) ξ
  have hK : Tame K := tame S (plane_cont k) ξ
  have hb := exp_covariance ρ hH hK hs
  have hm (F : (I → Spin 2) → ℝ) : W * (∫ η, F (splice S η ξ) ∂ρ) = fixedMoment g S ξ F := by
    rw [law_mean]
    exact mul_div_cancel₀ _ hW.ne'
  have hd : defect g S h k ξ = W * ((∫ η, Real.exp (H η) * Real.exp (K η) ∂ρ) -
      (∫ η, Real.exp (H η) ∂ρ) * ∫ η, Real.exp (K η) ∂ρ) := by
    rw [defect, ← hm, ← hm fun σ => Real.exp (plane k σ), ← law_mean]
    ring
  have hj : W * (moment ρ H K ^ 9) ≤
      fixedMoment g S ξ (fun σ => Real.exp (18 * (|plane h σ| + |plane k σ|))) := by
    rw [← hm]
    refine mul_le_mul_of_nonneg_left ?_ hW.le
    have ht : Tame fun η => |H η| + |K η| :=
      tame S ((plane_cont h).abs.add (plane_cont k).abs) ξ
    have he (η : I → Spin 2) : Real.exp (2 * (|H η| + |K η|)) ^ 9 =
        Real.exp (18 * (|H η| + |K η|)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have hi := (ht.exp 18).integrable (ρ := ρ)
    have hx := (convexOn_pow 9).map_integral_le (μ := ρ)
      (f := fun η => Real.exp (2 * (|H η| + |K η|))) (continuous_pow 9).continuousOn isClosed_Ici
      (.of_forall fun η => (Real.exp_pos _).le) (ht.exp 2).integrable
      (by simpa only [Function.comp_def, he] using hi)
    simp only [he] at hx
    exact hx
  have hv (u v : ℝ) : value ρ H K (fun _ => 1) u v * |tiltedCov ρ H K u v| =
      W⁻¹ * |joint g S h k ξ u v| := by
    rw [← abs_of_pos (value_pos ρ hH hK u v), ← abs_mul, joint_eq g S h k ξ u v, abs_div,
      abs_of_pos hW, div_eq_inv_mul]
  simp only [hv, intervalIntegral.integral_const_mul] at hb
  rw [hd, abs_mul, abs_of_pos hW]
  refine (mul_le_mul_of_nonneg_left hb hW.le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (le_of_eq ?_)
  · calc W * (s * moment ρ H K ^ 9) = s * (W * moment ρ H K ^ 9) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hj hs.le
  · field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
