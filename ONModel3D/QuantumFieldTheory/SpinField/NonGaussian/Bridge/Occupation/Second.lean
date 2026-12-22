module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Neutral

/-! First moment and second moment of the same actual holding times.
The subtracted term in the second bound is the vacuum reading on the
original graph, independent of the path. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation

open MeasureTheory Sector
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

theorem two_marks (x y : I) {q : I → ℝ} (hq : 0 ≤ q) :
    marked g [x,y] 0 0 q = (1-q x) * ((1-q y) * vacuum g q) +
      tagged g q (double x) (double y) / 2 := by
  rw [marked_cons g hq,one_mark g _ hq,zero_add,marked_cons g hq,marked_cons g hq,
    marked,zero_add,unbalanced g (p := double x) (n := 0) (by simp),
    unbalanced g (p := 0) (n := double x) (by simp),
    unbalanced g (p := double x + double y) (n := 0) (by simp [Finset.sum_add_distrib]),
    unbalanced g (p := 0) (n := double x + double y) (by simp [Finset.sum_add_distrib]),
    base_comm g (double y) (double x)]
  change _ = _ + base g (double x) (double y) q / 2
  ring

theorem two_moment (a b x y : I) :
    tagged g 1 (unit b + double x) (unit a + double y) / 4 ≤ moment g a b [x,y] := by
  have hn (w : List I) (p n : I → ℕ) := marked_nonneg g (q := 1) zero_le_one le_rfl w p n
  have he (z : I) (w : List I) (p n : I → ℕ) : marked g (z::w) p n 1 =
      (marked g w (p + double z) n 1 + marked g w p (n + double z) 1) / 2 := by
    rw [marked_cons g zero_le_one,Pi.one_apply,sub_self,zero_mul,zero_add]
  rw [moment,active,ContinuousMap.add_apply,zero_add]
  refine le_add_of_nonneg_of_le (hn _ _ _) ?_
  rw [he,he y]
  change marked g [] (unit b + double x) (unit a + double y) 1 / 4 ≤ _
  linarith only [hn [] (unit b + double x + double y) (unit a),
    hn [y] (unit b) (unit a + double x)]

theorem first (a b x : I) :
    (∫ h, time x h ∂law g a b) = pairResponse g 1 a b x / 2 := by
  rw [read g a b (time_measurable x) (fun h => (time_bound x h).1)]
  have he : (∫⁻ h, ENNReal.ofReal (vacuum g (h 0) * time x h) ∂Walk.paths g a b (initial 1)) =
      ENNReal.ofReal (moment g a b [x]) := by
    rw [← identity]
    refine lintegral_congr_ae ?_
    filter_upwards [Walk.paths_bound g a b (h := initial 1) zero_le_one] with h hh
    rw [one_mark _ _ hh.1,time_eq hh.1 hh.2,mul_comm]
  rw [he,ENNReal.toReal_ofReal (moment_nonneg _ _ _ _),one_moment,pairResponse]
  ring

theorem second (a b x y : I) :
    residual g 1 (unit b + double x) (unit a + double y) / 4 -
      response g 1 a b * (residual g 1 (double x) (double y) / 2) ≤
        ∫ h, time x h * time y h ∂law g a b := by
  let c := residual g 1 (double x) (double y) / 2
  let f (h : History I) := time x h * time y h + c
  have hc : 0 ≤ c := div_nonneg (residual_nonneg _ _ _ _) zero_le_two
  have hn (h) : 0 ≤ time x h * time y h := mul_nonneg (time_bound _ _).1 (time_bound _ _).1
  have hm : Measurable (fun h => time x h * time y h) :=
    (time_measurable x).mul (time_measurable y)
  have hi : Integrable (fun h => time x h * time y h) (law g a b) :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun h => by
        rw [Real.norm_of_nonneg (hn h)]
        exact (mul_le_of_le_one_right (time_bound x h).1 (time_bound y h).2).trans (time_bound x h).2)
  have hw : ENNReal.ofReal (moment g a b [x,y]) ≤
      ∫⁻ h, ENNReal.ofReal (vacuum g (h 0) * f h) ∂Walk.paths g a b (initial 1) := by
    rw [← identity]
    refine lintegral_mono_ae ?_
    filter_upwards [Walk.paths_bound g a b (h := initial 1) zero_le_one] with h hh
    apply ENNReal.ofReal_le_ofReal
    rw [two_marks g x y hh.1,tagged_eq]
    unfold f c
    rw [time_eq hh.1 hh.2,time_eq hh.1 hh.2,mul_add,mul_div_assoc]
    exact add_le_add (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (residual_mono g hh.2 _ _) zero_le_two) (vacuum_pos _ _).le)
  have hf : Integrable f (law g a b) := hi.add (integrable_const c)
  have hn' (h) : 0 ≤ f h := add_nonneg (hn h) hc
  have hu : moment g a b [x,y] / vacuum g 1 ≤ ∫ h, f h ∂law g a b := by
    have hv : Measurable f := hm.add measurable_const
    have hpos := integral_nonneg (f := f) (μ := law g a b) hn'
    apply (ENNReal.ofReal_le_ofReal_iff hpos).mp
    rw [ENNReal.ofReal_div_of_pos (vacuum_pos g 1),ofReal_integral_eq_lintegral_ofReal hf
      (Filter.Eventually.of_forall hn'),law,lintegral_smul_measure,smul_eq_mul,mul_comm,
      lintegral_withDensity_eq_lintegral_mul _
        (f := fun h : History I => ENNReal.ofReal (vacuum g (h 0)))
        (((continuous_vacuum g).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal)
        hv.ennreal_ofReal,div_eq_mul_inv]
    apply mul_le_mul_left
    simpa only [Pi.mul_apply,ENNReal.ofReal_mul (vacuum_pos _ _).le] using hw
  unfold f at hu
  rw [integral_add hi (integrable_const c),integral_const,total_real,smul_eq_mul] at hu
  rw [sub_le_iff_le_add,Sector.residual,div_right_comm]
  exact (div_le_div_of_nonneg_right (two_moment g a b x y) (vacuum_pos _ _).le).trans hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation
end
