module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Statement
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Tile
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Copy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The pressure increase of a one-site potential on a prism is bounded by the
increase on a dyadic torus, with an error proportional to the surface of the
copies, moderate.md, section 8, item 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure

open Filter MeasureTheory LeeYang PhaseDiagram
open Large (prismMap action)

variable {N : ℕ+} {β : ℝ} {Φ : Spin N → ℝ}

/-- The action with a potential at every site. -/
def loaded {T : Type} [AddCommGroup T] [Fintype T] (β : ℝ) (p : Site →+ T) (Φ : Spin N → ℝ)
    (σ : T → Spin N) : ℝ := action β p σ + ∑ x, Φ (σ x)

section Torus

variable {T : Type} [AddCommGroup T] [Fintype T] (p : Site →+ T)

theorem continuous_action : Continuous (action (N := N) β p) :=
  continuous_const.mul (continuous_torusEnergy N p)

theorem continuous_loaded (hΦ : Continuous Φ) : Continuous (loaded β p Φ) :=
  (continuous_action p).add (continuous_finsetSum _ fun x _ => hΦ.comp (continuous_apply x))

/-- The increase of the logarithm of the partition function. -/
theorem log_mean_exp (hΦ : Continuous Φ) :
    Real.log (mean (action β p) fun σ => Real.exp (∑ x, Φ (σ x))) =
      Real.log (partition (loaded β p Φ)) - Real.log (partition (action (N := N) β p)) := by
  have h : (∫ σ, Real.exp (∑ x, Φ (σ x)) * Real.exp (action β p σ) ∂prior T N) =
      partition (loaded β p Φ) := by
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    dsimp only [loaded]
    rw [Real.exp_add, mul_comm]
  rw [mean, h]
  exact Real.log_div (LeeYang.partition_pos (continuous_loaded p hΦ)).ne'
    (LeeYang.partition_pos (continuous_action p)).ne'

end Torus

theorem integral_reindex {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (F : (A → Spin N) → ℝ) :
    (∫ η : B → Spin N, F (η ∘ e) ∂prior B N) = ∫ η, F η ∂prior A N := by
  have h := measurePreserving_piCongrLeft (fun _ : A => sphereLaw N) e.symm
  refine Eq.trans ?_ (h.integral_comp' F)
  apply integral_congr_ae
  filter_upwards with η
  apply congrArg F
  funext a
  simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Spin N)
    e.symm η (e a)).symm

namespace Tiling

variable {k n M : ℕ} (S : Tiling k n M) [NeZero n] [NeZero M]

theorem integral_copies (Φ : Spin N → ℝ) :
    (∫ σ : ZMod n × ZMod M × ZMod M → Spin N,
      Real.exp (∑ c, loaded β (dyadicProjection k) Φ fun x => σ (S.site (c, x)))
        ∂prior (ZMod n × ZMod M × ZMod M) N) =
      partition (loaded β (dyadicProjection k) Φ) ^ Fintype.card S.Copy := by
  let F : (S.Copy → DyadicTorus k → Spin N) → ℝ := fun y =>
    ∏ c, Real.exp (loaded β (dyadicProjection k) Φ (y c))
  have h1 := integral_reindex S.site fun η : S.Copy × DyadicTorus k → Spin N => F (Function.curry η)
  rw [Large.Cylinder.integral_curry F] at h1
  simp only [Real.exp_sum]
  exact h1.trans (integral_fintype_prod_eq_pow
    fun x : DyadicTorus k → Spin N => Real.exp (loaded β (dyadicProjection k) Φ x))

/-- The logarithms of the partition functions of the prism and of the copies. -/
theorem abs_log_partition_sub_le (hβ : 0 ≤ β) (hΦ : Continuous Φ) :
    |Real.log (partition (loaded β (prismMap n M) Φ)) -
      Fintype.card S.Copy * Real.log (partition (loaded β (dyadicProjection k) Φ))| ≤
        β * (6 * ((2:ℝ)^(k+2))^2 * Fintype.card S.Copy) := by
  let P := ZMod n × ZMod M × ZMod M
  let R := β * (6 * ((2:ℝ)^(k+2))^2 * Fintype.card S.Copy)
  let G : (P → Spin N) → ℝ := fun σ => ∑ c, loaded β (dyadicProjection k) Φ fun x => σ (S.site (c, x))
  have hG : Continuous G := continuous_finsetSum _ fun c _ =>
    (continuous_loaded _ hΦ).comp (continuous_pi fun x => continuous_apply _)
  have hH := continuous_loaded (β := β) (prismMap n M) hΦ
  have hd (σ : P → Spin N) : |loaded β (prismMap n M) Φ σ - G σ| ≤ R := by
    have h1 : loaded β (prismMap n M) Φ σ - G σ = β * (torusEnergy (prismMap n M) σ -
        ∑ c, torusEnergy (dyadicProjection k) fun x => σ (S.site (c, x))) := by
      have h2 : ∑ x, Φ (σ x) = ∑ c, ∑ x, Φ (σ (S.site (c, x))) := by
        rw [← S.site.sum_comp, Fintype.sum_prod_type]
      simp only [G, loaded, action, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h2]
      ring
    rw [h1, abs_mul, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left (S.abs_energy_sub_le σ) hβ
  have hZ : ∫ σ, Real.exp (G σ) ∂prior P N =
      partition (loaded β (dyadicProjection k) Φ) ^ Fintype.card S.Copy := S.integral_copies Φ
  have hB := LeeYang.partition_pos (continuous_loaded (β := β) (dyadicProjection k) hΦ)
  have hP := LeeYang.partition_pos hH
  have hi {F : (P → Spin N) → ℝ} (hF : Continuous F) : Integrable F (prior P N) :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : partition (loaded β (prismMap n M) Φ) ≤
      Real.exp R * partition (loaded β (dyadicProjection k) Φ) ^ Fintype.card S.Copy := by
    rw [← hZ, ← integral_const_mul]
    refine integral_mono (hi hH.rexp) (hi (continuous_const.mul hG.rexp)) fun σ => ?_
    dsimp only
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [(abs_le.mp (hd σ)).2]
  have h2 : Real.exp (-R) * partition (loaded β (dyadicProjection k) Φ) ^ Fintype.card S.Copy ≤
      partition (loaded β (prismMap n M) Φ) := by
    rw [← hZ, ← integral_const_mul]
    refine integral_mono (hi (continuous_const.mul hG.rexp)) (hi hH.rexp) fun σ => ?_
    dsimp only
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [(abs_le.mp (hd σ)).1]
  have h3 := Real.log_le_log hP h1
  have h4 := Real.log_le_log (mul_pos (Real.exp_pos _) (pow_pos hB _)) h2
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hB _).ne', Real.log_exp, Real.log_pow] at h3 h4
  exact abs_le.mpr ⟨by linarith only [h4], by linarith only [h3]⟩

/-- The pressure increase of the prism is at most that of the copies and a surface term. -/
theorem log_mean_le (hβ : 0 ≤ β) (hΦ : Continuous Φ) :
    Real.log (mean (action β (prismMap n M)) fun σ => Real.exp (∑ x, Φ (σ x))) ≤
      Fintype.card S.Copy * Real.log (mean (action β (dyadicProjection k))
        fun σ => Real.exp (∑ x, Φ (σ x))) + 12 * β * ((2:ℝ)^(k+2))^2 * Fintype.card S.Copy := by
  have h0 : loaded β (prismMap n M) (fun _ : Spin N => 0) = action β (prismMap n M) := by
    funext σ
    simp [loaded]
  have h0' : loaded β (dyadicProjection k) (fun _ : Spin N => 0) = action β (dyadicProjection k) := by
    funext σ
    simp [loaded]
  have h1 := (abs_le.mp (S.abs_log_partition_sub_le hβ hΦ)).2
  have h2 := (abs_le.mp (S.abs_log_partition_sub_le (N := N) hβ
    (continuous_const (y := (0:ℝ))))).1
  rw [h0, h0'] at h2
  rw [log_mean_exp _ hΦ, log_mean_exp _ hΦ]
  linarith only [h1, h2]

end Tiling

theorem continuous_planar (a b : Fin N) : Continuous (planar a b) := by
  have h (c : Fin N) : Continuous fun s : Spin N => s.val c :=
    (EuclideanSpace.proj c).continuous.comp continuous_subtypeVal
  exact ((h a).pow 2).add ((h b).pow 2)

/-- The pressure increase of an easy plane on prisms with sides of large divisibility. -/
theorem prism_bound (hβ : 0 ≤ β) {a b : Fin N} (h : PressureBound β a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∃ q : ℕ, 0 < q ∧
      ∀ (n M : ℕ) [NeZero n] [NeZero M], q ∣ n → q ∣ M →
        Real.log (mean (action β (prismMap n M)) (fun σ : ZMod n × ZMod M × ZMod M → Spin N =>
          Real.exp (s * ∑ x, (planar a b (σ x) - 2 / N)))) ≤
            C * s ^ (23/19 : ℝ) * (n * M^2) := by
  obtain ⟨C, hC, hP⟩ := h
  refine ⟨C + 1, by positivity, fun s hs hs1 => ?_⟩
  have hy : 0 < s ^ (23/19 : ℝ) := Real.rpow_pos_of_pos hs _
  have hl : Tendsto (fun k : ℕ => 12 * β / (2:ℝ)^(k+2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 2))
  obtain ⟨k, hk, hk'⟩ := ((hP s hs hs1).and (hl.eventually (gt_mem_nhds hy))).exists
  refine ⟨2^(k+2), by positivity, fun n M _ _ hn hM => ?_⟩
  obtain ⟨S⟩ := exists_tiling hn hM
  let Φ : Spin N → ℝ := fun t => s * (planar a b t - 2 / N)
  have hΦ : Continuous Φ := continuous_const.mul ((continuous_planar a b).sub continuous_const)
  have h1 := S.log_mean_le hβ hΦ
  simp only [Φ, ← Finset.mul_sum] at h1
  have hB : (0:ℝ) < (2:ℝ)^(k+2) := by positivity
  have hc : (Fintype.card (DyadicTorus k) : ℝ) = ((2:ℝ)^(k+2))^3 := by
    simp [ZMod.card]
  rw [hc] at hk
  have h2 := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) (Fintype.card S.Copy))
  have h3 := (div_lt_iff₀ hB).mp hk'
  have h4 := mul_le_mul_of_nonneg_right h3.le
    (by positivity : 0 ≤ ((2:ℝ)^(k+2))^2 * Fintype.card S.Copy)
  rw [← S.card_eq]
  refine h1.trans ?_
  linarith only [h2, h4]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure
end
