module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ClusterForm
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CompactControl

/-! Uniform quadratic bounds on the two factors of a translated word.
The connected difference has the same control for all displacements. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction

open Critical MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (clusterTensor translateTest translateTest_apply)
open scoped Topology

variable {N : ℕ+} {ν : ℕ → ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {n : ℕ}

variable {m : ℕ}

theorem Joint.wordSquare (h : Joint ν a M)
    (l : Fin n → Fin N) (f : Test 2 n) :
    Tendsto (fun p => ∫ σ, ‖word (ν p.1) (a p.1) p.2 l f σ‖^2 ∂(ν p.1).toMeasure)
      jointFilter (𝓝 (Critical.wordSquare M l f)) := by
  simp only [integral_word_square]
  exact Complex.continuous_re.continuousAt.tendsto.comp (h.tendsto _ _ _)

theorem Joint.wordSquare_nonneg (h : Joint ν a M)
    (l : Fin n → Fin N) (f : Test 2 n) : 0 ≤ Critical.wordSquare M l f := by
  exact ge_of_tendsto (h.wordSquare l f) (Eventually.of_forall fun _ =>
    integral_nonneg fun _ => sq_nonneg _)

theorem Joint.wordSquare_translate (h : Joint ν a M)
    (l : Fin n → Fin N) (v : Point 2) (f : Test 2 n) :
    Critical.wordSquare M l (translateTest v f) = Critical.wordSquare M l f := by
  unfold Critical.wordSquare
  apply congrArg Complex.re
  apply h.translation _ v
  intro x
  simp only [doubleTest_apply,translateTest_apply]

theorem Joint.decay_bound (h : Joint ν a M)
    (l : Fin n → Fin N) (f : Test 2 n) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x, ‖f x‖ ≤ c * ∏ j, decay (x j)) :
    ‖M n l f‖ ≤ growthConstant * (n.factorial : ℝ)^2 * c := by
  apply le_of_tendsto (h.tendsto n l f).norm
  filter_upwards with p
  let S := box p.2
  let b := a p.1
  let w (z : Fin n → ↥S) := jointWeight (ν p.1) b l (fun i => (z i).val)
  let x (z : Fin n → ↥S) := jointPoint b (fun i => (z i).val)
  have hw (z) : 0 ≤ w z := (h.rows p.1).positive.jointWeight_nonneg b l _
  have hb : (∑ z, w z * ∏ j, decay (x z j)) ≤ growthConstant * (n.factorial : ℝ)^2 :=
    (weighted_product_eq_joint (ν p.1) b S l (fun _ => decay)).symm.trans_le
      ((h.rows p.1).pressure.integral_decay_product_le (h.rows p.1).reflected.stationary
        (h.rows p.1).positive.twoPoint_nonneg b S l)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hc)
  rw [jointSum_apply, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun z _ => ?_
  change ‖(w z : ℂ) * f (x z)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw z)]
  exact (mul_le_mul_of_nonneg_left (hf (x z)) (hw z)).trans_eq (by ring)

theorem Joint.wordSquare_zero (h : Joint ν a M)
    (l : Fin n → Fin N) :
    Tendsto (Critical.wordSquare M l) (𝓝 0) (𝓝 0) := by
  let C := growthConstant * ((n+n).factorial : ℝ)^2
  have hb (f : Test 2 n) : Critical.wordSquare M l f ≤ C * (growthSeminorm (n*4) f)^2 :=
    (Complex.re_le_norm _).trans (h.decay_bound _ _ (sq_nonneg _) (weighted_doubleTest f))
  refine squeeze_zero (h.wordSquare_nonneg l) hb ?_
  simpa only [zero_pow (by decide : 2 ≠ (0:ℕ)), mul_zero] using
    (((tendsto_growth_zero n (n*4)).pow 2).const_mul C)

theorem Joint.compact_control (h : Joint ν a M)
    {K : Set (Config 2 n)} (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Fin n → Fin N) (f : Test 2 n) (D : ℝ), 0 ≤ D →
      (∀ x, f x ≠ 0 → x ∈ K) → (∀ x, ‖f x‖ ≤ D) → ‖M n l f‖ ≤ C * D := by
  let w (x : Config 2 n) := ∏ i, decay (x i)
  have hw (x) : 0 < w x := Finset.prod_pos fun i _ => decay_pos _
  have hc : Continuous w := continuous_finsetProd _ fun i _ =>
    continuous_decay.comp (continuous_apply i)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    (hc.inv₀ fun x => (hw x).ne').continuousOn
  have hg := growthConstant_pos
  refine ⟨growthConstant * (n.factorial : ℝ)^2 * |B|,by positivity,?_⟩
  intro l f D hD hs hf
  rw [mul_assoc _ |B|]
  refine h.decay_bound l f (by positivity) ?_
  intro x
  by_cases hx : f x = 0
  · rw [hx,norm_zero]
    exact mul_nonneg (by positivity) (hw x).le
  have hle : (w x)⁻¹ ≤ |B| :=
    (le_trans (le_abs_self _) (by simpa only [Pi.inv_apply,Real.norm_eq_abs] using hB x (hs x hx))).trans
      (le_abs_self _)
  have h1 := (inv_le_iff_one_le_mul₀ (hw x)).mp hle
  exact (hf x).trans ((le_mul_of_one_le_right hD h1).trans_eq (by unfold w; ring))

theorem Joint.clusterGap_le_of_eventually (h : Joint ν a M)
    (l : Fin n → Fin N) (q : Fin m → Fin N)
    (f : Test 2 n) (g : Test 2 m) (v : Point 2) {K : ℝ}
    (hb : ∀ᶠ p in jointFilter,
      let F := word (ν p.1) (a p.1) p.2 l f
      let G := word (ν p.1) (a p.1) p.2 q (translateTest (-v) g)
      ‖cross (ν p.1) F G‖ ≤ K * Real.sqrt (meanSquare (ν p.1) F * meanSquare (ν p.1) G)) :
    ‖clusterGap M l q f g v‖ ≤ K * Real.sqrt (Critical.wordSquare M l f *
      Critical.wordSquare M q g) := by
  have ht' := h.translation q (-v) g _ (translateTest_apply _ _)
  have hj := (h.tendsto (n+m) (Fin.append l q) (clusterTensor f g v)).sub
    ((h.tendsto n l f).mul (h.tendsto m q (translateTest (-v) g)))
  have hs := ((h.wordSquare l f).mul (h.wordSquare q (translateTest (-v) g))).sqrt.const_mul K
  rw [ht'] at hj
  rw [h.wordSquare_translate] at hs
  apply le_of_tendsto_of_tendsto hj.norm hs
  filter_upwards [hb] with p hbound
  dsimp only at hbound
  rw [cross_word] at hbound
  exact hbound

/-- Uniform in the displacement, including displacements where the
supports overlap. -/
theorem Joint.clusterGap_le (h : Joint ν a M)
    (l : Fin n → Fin N) (q : Fin m → Fin N)
    (f : Test 2 n) (g : Test 2 m) (v : Point 2) :
    ‖clusterGap M l q f g v‖ ≤ 4 * Real.sqrt (Critical.wordSquare M l f *
      Critical.wordSquare M q g) :=
  h.clusterGap_le_of_eventually l q f g v (Eventually.of_forall fun p =>
    cross_le (ν p.1) (continuous_word _ _ _ _ _) (continuous_word _ _ _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction
