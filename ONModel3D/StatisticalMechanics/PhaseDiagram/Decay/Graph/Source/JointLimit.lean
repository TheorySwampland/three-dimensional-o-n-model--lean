module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Joint
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! The polynomials truncated in both sign groups converge to the mean of the exponential
source, locally uniformly in all complex variables, continuity/cone-source.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source

open Filter
open scoped Topology Uniformity
open StatisticalMechanics.LeeYang (prior partition)
open LayerBridge.Capacity (exchange continuous_exchange)

variable {I E A B : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype B] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {f : A → I → ℝ} {g : B → I → ℝ}

theorem norm_pow_sub_le {a b : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (n : ℕ) :
    ‖a ^ (n + 1) - b ^ (n + 1)‖ ≤ (n + 1) * (‖a - b‖ * r ^ n) := by
  have hr : 0 ≤ r := (norm_nonneg a).trans ha
  induction n with
  | zero => simp
  | succ n ih =>
    have he : a ^ (n + 1 + 1) - b ^ (n + 1 + 1) =
        a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 := mul_le_mul ha ih (norm_nonneg _) hr
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg b) hb (n + 1))
      (norm_nonneg (a - b))
    refine (add_le_add h1 h2).trans_eq ?_
    push_cast
    ring

/-- The error of the compound power, uniformly on discs. -/
theorem power_error (z : ℂ) {n : ℕ} (hn : 0 < n) :
    ‖(1 + z / n) ^ n - Complex.exp z‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ / n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h0 : (0 : ℝ) < (m.succ : ℕ) := by exact_mod_cast hn
  set y : ℂ := z / (m.succ : ℕ) with hy
  have hny : ‖y‖ = ‖z‖ / (m.succ : ℕ) := by rw [hy, norm_div, Complex.norm_natCast]
  have he : Complex.exp z = Complex.exp y ^ (m + 1) := by
    rw [← Complex.exp_natCast_mul, hy]
    congr 1
    have : ((m.succ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have ha : ‖1 + y‖ ≤ Real.exp ‖y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, add_comm]
    exact Real.add_one_le_exp _
  have hb : ‖Complex.exp y‖ ≤ Real.exp ‖y‖ := Complex.norm_exp_le_exp_norm y
  have hd : ‖1 + y - Complex.exp y‖ ≤ ‖y‖ ^ 2 * Real.exp ‖y‖ := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp y 2
    rw [norm_sub_rev]
    simpa [Finset.sum_range_succ] using h
  rw [he]
  refine (norm_pow_sub_le ha hb m).trans ?_
  have h1 : (m + 1 : ℝ) * (‖1 + y - Complex.exp y‖ * Real.exp ‖y‖ ^ m) ≤
      (m + 1 : ℝ) * (‖y‖ ^ 2 * Real.exp ‖y‖ * Real.exp ‖y‖ ^ m) := by gcongr
  refine h1.trans_eq ?_
  have h2 : Real.exp ‖y‖ * Real.exp ‖y‖ ^ m = Real.exp ‖z‖ := by
    rw [← pow_succ', ← Real.exp_natCast_mul, hny]
    congr 1
    field_simp
  rw [mul_assoc (‖y‖ ^ 2), h2, hny]
  push_cast
  field_simp

/-- Dominated convergence for the complex mean. -/
theorem tendsto_average {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → (I → Spin N) → ℂ} {G : (I → Spin N) → ℂ} {K : ℝ} (hF : ∀ p, Continuous (F p))
    (hK : ∀ᶠ p in l, ∀ σ, ‖F p σ‖ ≤ K) (hG : ∀ σ, Tendsto (fun p => F p σ) l (𝓝 (G σ))) :
    Tendsto (fun p => average u v J (F p)) l (𝓝 (average u v J G)) := by
  have hc : Continuous fun σ : I → Spin N => (Real.exp (exchange u v J σ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_exchange (u := u) (v := v) (J := J) N))
  refine Tendsto.div_const (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun σ => K * ‖(Real.exp (exchange u v J σ) : ℂ)‖)
    (.of_forall fun p => ((hF p).mul hc).aestronglyMeasurable) (hK.mono fun p hp =>
      .of_forall fun σ => ?_) ?_ (.of_forall fun σ => (hG σ).mul_const _)) _
  · rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hp σ) (norm_nonneg _)
  · exact (continuous_const.mul hc.norm).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Joint convergence in the order and in the variables. -/
theorem tendsto_joint (u v : E → I) (J : E → ℝ) (i j : Fin N) (f : A → I → ℝ) (g : B → I → ℝ)
    (w₀ : A ⊕ B → ℂ) :
    Tendsto (fun p : ℕ × (A ⊕ B → ℂ) => joint u v J i j f g p.1 p.2) (atTop ×ˢ 𝓝 w₀)
      (𝓝 (total u v J i j f g w₀)) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ (c : A ⊕ B) (σ : I → Spin N), ‖leg i j f g c σ‖ ≤ K := by
    have h (c : A ⊕ B) : ∃ K : ℝ, ∀ σ : I → Spin N, ‖leg i j f g c σ‖ ≤ K := by
      obtain ⟨K, hK⟩ := (isCompact_univ (X := I → Spin N)).exists_bound_of_continuousOn
        (continuous_leg i j f g c).continuousOn
      exact ⟨K, fun σ => hK σ (Set.mem_univ σ)⟩
    choose K hK using h
    exact ⟨∑ c, |K c|, fun c σ => (hK c σ).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun c => |K c|) (fun c _ => abs_nonneg _) (Finset.mem_univ c)))⟩
  have hn : ∀ᶠ p : ℕ × (A ⊕ B → ℂ) in atTop ×ˢ 𝓝 w₀, 0 < p.1 :=
    tendsto_fst.eventually (eventually_gt_atTop 0)
  have hsnd : Tendsto (fun p : ℕ × (A ⊕ B → ℂ) => p.2) (atTop ×ˢ 𝓝 w₀) (𝓝 w₀) := tendsto_snd
  have hw : ∀ᶠ p : ℕ × (A ⊕ B → ℂ) in atTop ×ˢ 𝓝 w₀, ∀ c, ‖p.2 c‖ ≤ ‖w₀ c‖ + 1 := by
    refine eventually_all.mpr fun c => ?_
    exact ((((continuous_apply c).norm.tendsto w₀).comp hsnd).eventually
      (gt_mem_nhds (lt_add_one ‖w₀ c‖))).mono fun p hp => le_of_lt hp
  refine tendsto_average (K := ∏ c, Real.exp ((‖w₀ c‖ + 1) * K)) (fun p => ?_) ?_ fun σ => ?_
  · exact continuous_finsetProd _ fun c _ =>
      (continuous_const.add (continuous_const.mul (continuous_leg i j f g c))).pow _
  · filter_upwards [hn, hw] with p hp hq σ
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun c _ => norm_nonneg _) fun c _ => ?_
    have h0 : (0 : ℝ) < p.1 := by exact_mod_cast hp
    have h1 : ‖1 + p.2 c / p.1 * leg i j f g c σ‖ ≤ Real.exp ((‖w₀ c‖ + 1) * K / p.1) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_div, Complex.norm_natCast, add_comm]
      refine le_trans ?_ (Real.add_one_le_exp _)
      have := mul_le_mul (hq c) (hK c σ) (norm_nonneg _) (by positivity)
      rw [div_mul_eq_mul_div]
      gcongr
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 _).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    field_simp
  · rw [Complex.exp_sum]
    refine tendsto_finsetProd _ fun c _ => ?_
    have hz : Tendsto (fun p : ℕ × (A ⊕ B → ℂ) => p.2 c * leg i j f g c σ) (atTop ×ˢ 𝓝 w₀)
        (𝓝 (w₀ c * leg i j f g c σ)) :=
      (((continuous_apply c).tendsto w₀).comp hsnd).mul_const _
    have hi : Tendsto (fun p : ℕ × (A ⊕ B → ℂ) => ((p.1 : ℝ))⁻¹) (atTop ×ˢ 𝓝 w₀) (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat.comp tendsto_fst
    have he : Tendsto (fun p : ℕ × (A ⊕ B → ℂ) =>
        (1 + p.2 c / p.1 * leg i j f g c σ) ^ p.1 - Complex.exp (p.2 c * leg i j f g c σ))
          (atTop ×ˢ 𝓝 w₀) (𝓝 0) := by
      refine squeeze_zero_norm' (hn.mono fun p hp => ?_)
        (by simpa using ((hz.norm.pow 2).mul (Real.continuous_exp.tendsto _ |>.comp hz.norm)).mul hi)
      have h := power_error (p.2 c * leg i j f g c σ) hp
      rw [div_mul_eq_mul_div]
      exact h.trans_eq (by rw [norm_mul, div_eq_mul_inv])
    simpa using he.add ((Complex.continuous_exp.tendsto _).comp hz)

theorem continuous_total (u v : E → I) (J : E → ℝ) (i j : Fin N) (f : A → I → ℝ)
    (g : B → I → ℝ) : Continuous (total u v J i j f g) := by
  have hF : Continuous fun p : (A ⊕ B → ℂ) × (I → Spin N) =>
      Complex.exp (∑ c, p.1 c * leg i j f g c p.2) * (Real.exp (exchange u v J p.2) : ℂ) :=
    (continuous_finsetSum _ fun c _ => ((continuous_apply c).comp continuous_fst).mul
      ((continuous_leg i j f g c).comp continuous_snd)).cexp.mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_exchange (u := u) (v := v) (J := J) N).comp continuous_snd)))
  have h := continuous_parametric_integral_of_continuous (μ := prior I N)
    (f := fun (w : A ⊕ B → ℂ) σ => Complex.exp (∑ c, w c * leg i j f g c σ) *
      (Real.exp (exchange u v J σ) : ℂ)) hF isCompact_univ
  simp only [MeasureTheory.Measure.restrict_univ] at h
  exact h.div_const _

/-- Locally uniform convergence of the truncations. -/
theorem joint_locallyUniform (u v : E → I) (J : E → ℝ) (i j : Fin N) (f : A → I → ℝ)
    (g : B → I → ℝ) :
    TendstoLocallyUniformly (joint u v J i j f g) (total u v J i j f g) atTop :=
  tendstoLocallyUniformly_iff_forall_tendsto.mpr fun w₀ =>
    ((((continuous_total u v J i j f g).tendsto w₀).comp tendsto_snd).prodMk_nhds
      (tendsto_joint u v J i j f g w₀)).mono_right (nhds_le_uniformity _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source
end
