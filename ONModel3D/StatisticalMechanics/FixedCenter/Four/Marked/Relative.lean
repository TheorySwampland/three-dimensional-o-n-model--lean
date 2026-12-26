module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked.Ward
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Relative
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Bracket

/-! Changing to angles relative to the marked site gives the estimate by
the magnetization at the other end, including coincident endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked

open LeeYang MeasureTheory PhaseDiagram Large.Plane Moderate.Compare

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N} {hab : a ≠ b}
  {J : E → ℝ} {g : I → ℝ} {U : (I → Spin N) → ℝ} {u v : E → I}

private theorem relative_nonpos (u v : E → I) {A : E ⊕ I → ℝ} (hA : ∀ k, 0 ≤ A k) (i j : I) :
    (∫ x, XY.im (x i) * XY.im (x j / x i) * XY.angleWeight (charge u v) A 1 x
      ∂XY.product I) ≤ 0 := by
  have hc : Continuous (fun x : I → Circle => XY.im (x i) * XY.im (x j / x i) *
      XY.angleWeight (charge u v) A 1 x) :=
    ((continuous_im i).mul (XY.continuous_im.comp ((continuous_apply j).div'
      (continuous_apply i)))).mul (XY.continuous_angleWeight _ _ _)
  let G : C(I → Circle,ℝ) := sine i * pinnedSine i j *
    ⟨fun y => Real.exp (exponent u v A i y),(exponent u v A i).continuous.rexp⟩
  have hG : G ∈ quadrant I := mul_mem (mul_mem (quadrant_sine i) (pinnedSine_mem i j))
    (quadrant_exp (exponent_mem u v hA i))
  rw [← integral_relative i hc, ← neg_nonneg, ← integral_neg]
  refine (quadrant_integral_nonneg hG).trans_eq (integral_congr_ae (ae_of_all _ fun y => ?_))
  have h1 : XY.im (relative i y i) = -XY.im (y i) := by
    rw [relative_self, XY.im, Circle.coe_inv_eq_conj, Complex.conj_im]
    rfl
  have h2 : XY.im (relative i y j / relative i y i) = pinnedSine i j y := by
    rw [relative_div, pinnedSine_apply]
    simp [pinned]
  dsimp only
  rw [h1, h2, weight_relative, neg_mul, neg_mul, neg_neg]
  rfl

private theorem marked_identity (z w : Circle) :
    4 * (XY.re z * XY.im z * XY.im w) + XY.re (z * z * w) =
      XY.re w + 2 * (XY.im z * XY.im (w / z)) := by
  have hx : XY.re w + 2 * (XY.im z * XY.im (w / z)) = XY.re (w / z / z) := by
    have h := XY.real_mul z (w / z)
    rw [mul_div_cancel] at h
    rw [XY.real_div (w / z)]
    linarith only [h]
  rw [hx, div_div, XY.real_mul, XY.real_div]
  simp only [XY.im, XY.re, Circle.coe_mul, Complex.mul_im, Complex.mul_re]
  ring

private theorem marked_bracket (hJ : ∀ e, 0 ≤ J e) (hg : ∀ i, 0 ≤ g i) (σ : I → Spin N)
    (i j : I) :
    4 * bracket a b u v J g σ (fun x => XY.re (x i) * XY.im (x i) * XY.im (x j)) ≤
      bracket a b u v J g σ (fun x => XY.re (x j)) := by
  let B := bracket a b u v J g σ
  have ht : B (fun x => XY.im (x i) * XY.im (x j / x i)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (relative_nonpos u v (coupling_nonneg u v hJ hg σ) i j) (XY.partition_pos _ _ _).le
  have hp : 0 ≤ B (fun x => XY.re (x i * x i * x j)) :=
    (XY.fourier_nonneg _ (coupling_nonneg u v hJ hg σ)
      (XY.evaluation i * XY.evaluation i * XY.evaluation j)).trans_eq (bracket_character _ σ).symm
  have h1 : Continuous (fun x : I → Circle => 4 * (XY.re (x i) * XY.im (x i) * XY.im (x j))) :=
    continuous_const.mul (((continuous_re i).mul (continuous_im i)).mul (continuous_im j))
  have h2 : Continuous (fun x : I → Circle => XY.re (x i * x i * x j)) :=
    XY.continuous_re.comp (((continuous_apply i).mul (continuous_apply i)).mul (continuous_apply j))
  have h3 : Continuous (fun x : I → Circle => 2 * (XY.im (x i) * XY.im (x j / x i))) :=
    continuous_const.mul ((continuous_im i).mul
      (XY.continuous_im.comp ((continuous_apply j).div' (continuous_apply i))))
  have he := congrArg B (funext fun x : I → Circle => marked_identity (x i) (x j))
  unfold B at ht hp he
  rw [bracket_add h1 h2, bracket_add (continuous_re j) h3, bracket_const_mul,
    bracket_const_mul] at he
  linarith only [ht, hp, he]

theorem triple_le (h : Easy hab J g U) (u v : E → I) (i j : I) :
    Sign.triple (mean (energy a u v J g U)) a b i j ≤
      Column.mag (mean (energy a u v J g U)) a j := by
  rw [← mean_triple h, Column.mag, ← mean_magnet h]
  refine LayerBridge.Capacity.mean_mono (h.continuous_energy u v) (continuous_triple u v i j)
    (continuous_magnet u v j) fun σ => ?_
  have hs : radius a b (σ i) * radius a b (σ i) ≤ 1 :=
    (sq _).symm.trans_le (pow_le_one₀ (radius_nonneg _) (radius_le_one _))
  have hm : 0 ≤ magnet a b u v J g σ j := magnet_nonneg h.bond h.field σ j
  have hr := mul_le_of_le_one_left hm hs
  have hn (k : I) : 0 ≤ radius a b (σ k) := radius_nonneg _
  have hl := mul_le_mul_of_nonneg_left
    (marked_bracket (a := a) (b := b) (u := u) (v := v) h.bond h.field σ i j)
    (mul_nonneg (mul_nonneg (hn i) (hn i)) (hn j))
  unfold triple magnet
  unfold magnet at hm hr
  linarith only [hl, hr, hm]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked
end
