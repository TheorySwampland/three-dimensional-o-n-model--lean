module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor.Charge
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor.Product
public import ONModel3D.StatisticalMechanics.LeeYang.Bond

/-! The first mixed row for the two choices of longitudinal sign. Their
sum controls the marked moment and cancels the longitudinal covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked

open LeeYang Factor Column Moderate.Compare
open Large.Plane (energy)
open LayerBridge.Capacity (mean_add mean_sub mean_const_mul)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N} {hab : a ≠ b}
  {J : E → ℝ} {g : I → ℝ} {U H : (I → Spin N) → ℝ}

private theorem signed_add (hH : Continuous H) (a b : Fin N) (i j : I) :
    mixed H (leg a b i 1) (leg a b j 1) 2 1 + mixed H (leg a b i 1) (leg a b j (-1)) 2 1 =
      -4 * Sign.triple (mean H) a b i j := by
  have hc (s : ℝ) : Continuous fun σ => ((leg a b i 1 σ)^2 * (leg a b j s σ)^1).re :=
    Complex.continuous_re.comp (((continuous_leg _ _ _ _).pow 2).mul
      ((continuous_leg _ _ _ _).pow 1))
  rw [Factor.mixed, Factor.mixed, ← mean_add H (hc 1) (hc (-1)) hH, Sign.triple, ← mean_const_mul]
  refine congrArg (mean H) (funext fun σ => ?_)
  simp only [sq, pow_one, Complex.mul_re, Complex.mul_im, leg_re, leg_im]
  ring

private theorem signed_le (hH : Admits b H) (hab : a ≠ b) (i j : I)
    (hx : 0 ≤ mag (mean H) a i)
    (ha : 0 ≤ same (mean H) a b i i)
    (hc : |covariance H (fun σ => (σ i).val a) (fun σ => (σ j).val a)| ≤
      pair (mean H) b i j) {s : ℝ} (hs : |s| = 1) :
    -(4 * mag (mean H) a i * (pair (mean H) b i j -
        s * covariance H (fun σ => (σ i).val a) (fun σ => (σ j).val a))) ≤
      mixed H (leg a b i 1) (leg a b j s) 2 1 -
        same (mean H) a b i i * (s * mag (mean H) a j) := by
  have : Nonempty I := ⟨i⟩
  obtain ⟨u,hu,he⟩ := exists_leg hab i abs_one
  obtain ⟨v,hv,hf⟩ := exists_leg hab j hs
  have hr := (mixed_rows hH hu hv he hf).1
  obtain ⟨hi,hj⟩ := mixed_leg H a b i j s
  rw [hi, hj, (mixed_second H a b i j hs).1, mixed_pair hH.1] at hr
  simp only [Five.Harmonic.second, sq] at hr
  apply (abs_le.mp (hr.third (abs_of_nonneg hx) ha ?_)).1
  have ht := le_abs_self (s * covariance H (fun σ => (σ i).val a) (fun σ => (σ j).val a))
  rw [abs_mul, hs, one_mul] at ht
  apply le_of_eq
  have hn := sub_nonneg.mpr (ht.trans hc)
  rw [← abs_of_nonneg hn]
  congr 1
  rw [pair, covariance]
  ring

theorem covariance_le (h : Easy hab J g U) (u v : E → I) (i j : I) :
    |covariance (energy a u v J g U) (fun σ => (σ i).val a) (fun σ => (σ j).val a)| ≤
      pair (mean (energy a u v J g U)) b i j := by
  classical
  have ht (x y : I) : 0 ≤ (Pi.single x (1:ℝ) : I → ℝ) y := by
    rw [Pi.single_apply]
    split <;> positivity
  have hc := h.covariance_coord_le u v hab (ht i) (ht j)
  simp only [funext (LeeYang.projection_single i a), funext (LeeYang.projection_single j a),
    LeeYang.projection_single] at hc
  exact hc

theorem same_lower (h : Easy hab J g U) (u v : E → I) (i j : I) :
    let L := mean (energy a u v J g U)
    mag L a i * mag L a j - 2 * pair L b i j ≤ same L a b i j := by
  have hc := (abs_le.mp (covariance_le h u v i j)).1
  rw [covariance] at hc
  dsimp only [mag, same]
  rw [mean_sub _ (hH := h.continuous_energy u v) (hF := by fun_prop) (hG := by fun_prop)]
  unfold pair at hc ⊢
  linarith only [hc]

theorem triple_upper (h : Easy hab J g U) (u v : E → I) (i j : I) :
    let L := mean (energy a u v J g U)
    Sign.triple L a b i j ≤ 2 * mag L a i * pair L b i j := by
  have hs {s : ℝ} := signed_le (s := s) (h.admits u v) hab i j (first_nonneg h u v i)
    (split_mean_nonneg h u v i i) (covariance_le h u v i j)
  have ht := signed_add (h.continuous_energy u v) a b i j
  dsimp only
  linarith only [hs abs_one, hs (show |(-1:ℝ)| = 1 by simp), ht]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked
end
