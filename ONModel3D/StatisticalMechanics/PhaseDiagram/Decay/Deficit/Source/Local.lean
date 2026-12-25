module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Separated
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Cylinder
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! The separated estimate for bounded measurable observables of infinitely many sites, such as
conditional means given a half-space. They are limits of continuous observables of finitely
many sites with the same bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Stiffness.Markov (IsCylinder)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : Normal} {a b : ℤ}
  {F X Z : SpinConfiguration N → ℝ} {s l g : ℕ} {γ : Site → ℝ} {m M A B ε : ℝ} {U : Set Site}

/-- The restriction of a value to an interval around zero. -/
def clip (A t : ℝ) : ℝ := max (-A) (min A t)

theorem continuous_clip (A : ℝ) : Continuous (clip A) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem abs_clip_le (hA : 0 ≤ A) (t : ℝ) : |clip A t| ≤ A :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_of_le {t : ℝ} (h : |t| ≤ A) : clip A t = t := by
  rw [clip, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

theorem abs_clip_sub (A x y : ℝ) : |clip A x - clip A y| ≤ |x - y| := by
  rw [clip, clip, max_comm (-A), max_comm (-A)]
  refine (abs_max_sub_max_le_abs (min A x) (min A y) (-A)).trans ?_
  rw [min_comm A, min_comm A]
  exact (abs_min_sub_min_le_max x A y A).trans (by simp)

/-- Bounded observables are close to continuous ones of finitely many sites. -/
theorem exists_local (ν : ProbabilityMeasure (SpinConfiguration N)) (hX : Measurable X)
    (hd : DependsOn X U) (hA : ∀ σ, |X σ| ≤ A) (hε : 0 < ε) :
    ∃ T : C(SpinConfiguration N, ℝ), IsCylinder U T ∧ (∀ σ, |T σ| ≤ A) ∧
      ∫ σ, |X σ - T σ| ∂ν.toMeasure ≤ ε := by
  classical
  have hσ := ν.toMeasure.nonempty_of_neZero.some
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA hσ)
  obtain ⟨t⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let τ : SpinConfiguration N := fun _ => t
  let κ : SpinConfiguration N → SpinConfiguration N := keep U τ
  have hκ : Continuous κ := (keep U τ).continuous
  have hXκ (σ : SpinConfiguration N) : X (κ σ) = X σ :=
    hd fun x hx => keep_mem τ σ hx
  let μ := ν.toMeasure.map κ
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hκ.measurable.aemeasurable).mpr inferInstance
  have hi : Integrable X μ := Integrable.of_bound hX.aestronglyMeasurable A (.of_forall hA)
  obtain ⟨G, hG, hGi⟩ := hi.exists_boundedContinuous_integral_sub_le (half_pos hε)
  let T : C(SpinConfiguration N, ℝ) := ⟨fun σ => clip A (G (κ σ)),
    (continuous_clip A).comp (G.continuous.comp hκ)⟩
  have hTd : DependsOn (⇑T) U := fun σ σ' h => by
    change clip A (G (κ σ)) = clip A (G (κ σ'))
    rw [show κ σ = κ σ' from dependsOn_keep U τ h]
  have hT : ∫ σ, |X σ - T σ| ∂ν.toMeasure ≤ ε / 2 := by
    have h1 : ∫ σ, ‖X σ - G σ‖ ∂μ = ∫ σ, ‖X (κ σ) - G (κ σ)‖ ∂ν.toMeasure :=
      integral_map hκ.measurable.aemeasurable
        (hX.sub G.continuous.measurable).norm.aestronglyMeasurable
    rw [h1] at hG
    refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ?_
      (.of_forall fun σ => ?_)) hG
    · exact ((hi.sub hGi).comp_measurable hκ.measurable).norm
    · change |X σ - clip A (G (κ σ))| ≤ |X (κ σ) - G (κ σ)|
      rw [hXκ]
      nth_rewrite 1 [← clip_of_le (hA σ)]
      exact abs_clip_sub A _ _
  let S (n : ℕ) := (box n).filter (· ∈ U)
  let H (n : ℕ) := T.comp (keep (S n : Set Site) τ)
  have ht (σ : SpinConfiguration N) : Tendsto (fun n => H n σ) atTop (𝓝 (T σ)) := by
    have ha : Tendsto (fun n => keep (S n : Set Site) τ σ) atTop (𝓝 (κ σ)) := by
      apply tendsto_pi_nhds.mpr
      intro x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_subset_box {x}] with n hn
      have hx := hn (Finset.mem_singleton_self x)
      simp [κ, keep, S, hx]
    rw [← hTd (x := κ σ) (y := σ) (fun _ hx => keep_mem τ σ hx)]
    exact (T.continuous.tendsto _).comp ha
  have hTA (σ : SpinConfiguration N) : |T σ| ≤ A := abs_clip_le hA0 _
  have hlim : Tendsto (fun n => ∫ σ, |T σ - H n σ| ∂ν.toMeasure) atTop (𝓝 0) := by
    have h1 := tendsto_integral_of_dominated_convergence (μ := ν.toMeasure)
      (F := fun n σ => |T σ - H n σ|) (f := fun _ => 0) (fun _ => A + A)
      (fun n => (T.continuous.sub (H n).continuous).abs.aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun σ => by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (add_le_add (hTA σ) (hTA _)))
      (.of_forall fun σ => by
        have := ((ht σ).const_sub (T σ)).abs
        rwa [sub_self, abs_zero] at this)
    simpa using h1
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (half_pos hε)).exists
  refine ⟨H n, ⟨S n, fun _ hx => (Finset.mem_filter.mp hx).2, fun _ _ h =>
    congrArg T (dependsOn_keep _ τ h)⟩, fun σ => hTA _, ?_⟩
  have i1 : Integrable (fun σ => |X σ - T σ|) ν.toMeasure :=
    Integrable.of_bound (hX.sub T.continuous.measurable).abs.aestronglyMeasurable (A + A)
      (.of_forall fun σ => by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (add_le_add (hA σ) (hTA σ)))
  have i2 : Integrable (fun σ => |T σ - H n σ|) ν.toMeasure :=
    (T.continuous.sub (H n).continuous).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  calc ∫ σ, |X σ - H n σ| ∂ν.toMeasure
      ≤ ∫ σ, (|X σ - T σ| + |T σ - H n σ|) ∂ν.toMeasure :=
        integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (i1.add i2)
          (.of_forall fun σ => abs_sub_le _ _ _)
    _ = _ := integral_add i1 i2
    _ ≤ ε := by linarith

theorem moved_close (hr : IsReflectionPositiveState ν.toMeasure) (hγ : Cancels s l m γ)
    {F' : SpinConfiguration N → ℝ} (hF : Measurable F) (hF' : Measurable F')
    (hM : ∀ σ, |F σ| ≤ M) (hM' : ∀ σ, |F' σ| ≤ M) (hε : ∫ σ, |F σ - F' σ| ∂ν.toMeasure ≤ ε)
    (hε0 : 0 ≤ ε) : Measurable (moved s γ F) ∧
      Integrable (fun σ => |moved s γ F σ - moved s γ F' σ|) ν.toMeasure ∧
        ∫ σ, |moved s γ F σ - moved s γ F' σ| ∂ν.toMeasure ≤ m * ε := by
  have hs (z : Site) : Measurable fun σ : SpinConfiguration N => fun x => σ (x + z) :=
    (continuous_pi fun x => continuous_apply (x + z)).measurable
  have hme {G : SpinConfiguration N → ℝ} (hG : Measurable G) : Measurable (moved s γ G) := by
    have : moved s γ G = fun σ => ∑ z ∈ Table.Smooth.box s, γ z * G fun x => σ (x + z) :=
      funext fun σ => moved_apply σ
    rw [this]
    exact Finset.measurable_fun_sum _ fun z _ => (hG.comp (hs z)).const_mul (γ z)
  have hD : Integrable (fun σ => |F σ - F' σ|) ν.toMeasure :=
    Integrable.of_bound (hF.sub hF').abs.aestronglyMeasurable (M + M) (.of_forall fun σ => by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hM σ) (hM' σ)))
  have hi (z : Site) : Integrable (fun σ : SpinConfiguration N => |γ z| *
      |F (fun x => σ (x + z)) - F' fun x => σ (x + z)|) ν.toMeasure :=
    ((Ratio.Trace.Shift.stationary hr z).integrable_comp_of_integrable hD).const_mul _
  have h1 (σ : SpinConfiguration N) : |moved s γ F σ - moved s γ F' σ| ≤
      ∑ z ∈ Table.Smooth.box s, |γ z| * |F (fun x => σ (x + z)) - F' fun x => σ (x + z)| := by
    rw [moved_apply, moved_apply, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [← mul_sub, abs_mul]
    rfl
  have hI : Integrable (fun σ => |moved s γ F σ - moved s γ F' σ|) ν.toMeasure :=
    (integrable_finsetSum _ fun z _ => hi z).mono' ((hme hF).sub (hme hF')).abs.aestronglyMeasurable
      (.of_forall fun σ => by
        rw [Real.norm_eq_abs, abs_abs]
        exact h1 σ)
  refine ⟨hme hF, hI, (integral_mono hI (integrable_finsetSum _ fun z _ => hi z) h1).trans ?_⟩
  rw [integral_finsetSum _ fun z _ => hi z]
  have h2 (z : Site) : ∫ σ, |γ z| * |F (fun x => σ (x + z)) - F' fun x => σ (x + z)| ∂ν.toMeasure ≤
      |γ z| * ε := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hε) (abs_nonneg _)
    have hp := Ratio.Trace.Shift.stationary hr z
    have := integral_map hp.aemeasurable (f := fun σ => |F σ - F' σ|) (by
      rw [hp.map_eq]
      exact (hF.sub hF').abs.aestronglyMeasurable)
    rw [hp.map_eq] at this
    exact this.symm
  refine (Finset.sum_le_sum fun z _ => h2 z).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hγ.mass hε0

/-- One insertion between two bounded observables of the two sides, positive/branching.md (5).
The sides may read infinitely many sites. -/
theorem separated (hr : IsReflectionPositiveState ν.toMeasure) (hn : Steep ν n) (hab : a ≤ b)
    (hF : Measurable F) (hFd : DependsOn F {x | a ≤ n.ht x ∧ n.ht x ≤ b}) (hM : ∀ σ, |F σ| ≤ M)
    (hX : Measurable X) (hXd : DependsOn X {x | n.ht x ≤ a - g}) (hA : ∀ σ, |X σ| ≤ A)
    (hZ : Measurable Z) (hZd : DependsOn Z {x | b + g ≤ n.ht x}) (hB : ∀ σ, |Z σ| ≤ B)
    (hγ : Cancels s l m γ) (hl : 0 < l) (hg : 0 < g) :
    |∫ σ, X σ * (moved s γ F σ * Z σ) ∂ν.toMeasure| ≤
      m * (gain * s / g) ^ l * (M * (A * B)) := by
  have hσ := ν.toMeasure.nonempty_of_neZero.some
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM hσ)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA hσ)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB hσ)
  have hm : 0 ≤ m := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hγ.mass
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let K := m * M * B + A * B * m + A * (m * M) + 1
  have hK : 0 < K := by positivity
  obtain ⟨F', ⟨S, hS, hF'⟩, hM', hFe⟩ := exists_local ν hF hFd hM (div_pos hε hK)
  obtain ⟨X', ⟨S₁, hS₁, hX'⟩, hA', hXe⟩ := exists_local ν hX hXd hA (div_pos hε hK)
  obtain ⟨Z', ⟨S₂, hS₂, hZ'⟩, hB', hZe⟩ := exists_local ν hZ hZd hB (div_pos hε hK)
  have h1 := separated_local hr hn hab ⟨F'.continuous, S, hF', fun x hx => hS hx⟩ hM'
    (X := ⇑X') (Z := ⇑Z') ⟨X'.continuous, S₁, hX', fun x hx => hS₁ hx⟩ hA'
    ⟨Z'.continuous, S₂, hZ', fun x hx => hS₂ hx⟩ hB' hγ hl hg
  obtain ⟨c1, c2, c3⟩ := moved_close hr hγ hF F'.continuous.measurable hM hM' hFe (div_pos hε hK).le
  have c4 : Continuous (moved s γ F') := continuous_moved F'.continuous
  have bd {G G' : SpinConfiguration N → ℝ} {C : ℝ} (hG : Measurable G) (hG' : Measurable G')
      (h : ∀ σ, |G σ| ≤ C) (h' : ∀ σ, |G' σ| ≤ C) :
      Integrable (fun σ => |G σ - G' σ|) ν.toMeasure :=
    Integrable.of_bound (hG.sub hG').abs.aestronglyMeasurable (C + C) (.of_forall fun σ => by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (h σ) (h' σ)))
  have i1 := bd hX X'.continuous.measurable hA hA'
  have i3 := bd hZ Z'.continuous.measurable hB hB'
  have hbound (σ : SpinConfiguration N) :
      |X σ * (moved s γ F σ * Z σ) - X' σ * (moved s γ F' σ * Z' σ)| ≤
        (m * M * B * |X σ - X' σ| + A * B * |moved s γ F σ - moved s γ F' σ|) +
          A * (m * M) * |Z σ - Z' σ| := by
    have e : X σ * (moved s γ F σ * Z σ) - X' σ * (moved s γ F' σ * Z' σ) =
        ((X σ - X' σ) * (moved s γ F σ * Z σ) + X' σ * ((moved s γ F σ - moved s γ F' σ) * Z σ)) +
          X' σ * (moved s γ F' σ * (Z σ - Z' σ)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (moved_le hγ hM σ) (hB σ) (abs_nonneg _)
        (mul_nonneg hm hM0)) (abs_nonneg _)
    · rw [abs_mul, abs_mul]
      calc _ ≤ A * (|moved s γ F σ - moved s γ F' σ| * B) :=
            mul_le_mul (hA' σ) (mul_le_mul_of_nonneg_left (hB σ) (abs_nonneg _))
              (by positivity) hA0
        _ = _ := by ring
    · rw [abs_mul, abs_mul]
      calc _ ≤ A * (m * M * |Z σ - Z' σ|) :=
            mul_le_mul (hA' σ) (mul_le_mul_of_nonneg_right (moved_le hγ hM' σ) (abs_nonneg _))
              (by positivity) hA0
        _ = _ := by ring
  have j1 : Integrable (fun σ => X σ * (moved s γ F σ * Z σ)) ν.toMeasure :=
    Integrable.of_bound (hX.mul (c1.mul hZ)).aestronglyMeasurable (A * (m * M * B))
      (.of_forall fun σ => by
        rw [norm_mul, norm_mul]
        exact mul_le_mul (hA σ) (mul_le_mul (moved_le hγ hM σ) (hB σ) (abs_nonneg _)
          (mul_nonneg hm hM0)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hA0)
  have j2 : Integrable (fun σ => X' σ * (moved s γ F' σ * Z' σ)) ν.toMeasure :=
    (X'.continuous.mul (c4.mul Z'.continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 : |(∫ σ, X σ * (moved s γ F σ * Z σ) ∂ν.toMeasure) -
      ∫ σ, X' σ * (moved s γ F' σ * Z' σ) ∂ν.toMeasure| ≤ ε := by
    rw [← integral_sub j1 j2]
    have k1 := (i1.const_mul (m * M * B)).add (c2.const_mul (A * B))
    have k2 := k1.add (i3.const_mul (A * (m * M)))
    refine (norm_integral_le_of_norm_le (f := fun σ => X σ * (moved s γ F σ * Z σ) -
      X' σ * (moved s γ F' σ * Z' σ)) k2 (.of_forall fun σ => hbound σ)).trans ?_
    rw [integral_add' k1 (i3.const_mul (A * (m * M))),
      integral_add' (i1.const_mul (m * M * B)) (c2.const_mul (A * B)), integral_const_mul,
      integral_const_mul, integral_const_mul]
    have q : 0 ≤ ε / K := (div_pos hε hK).le
    calc _ ≤ m * M * B * (ε / K) + A * B * (m * (ε / K)) + A * (m * M) * (ε / K) := by gcongr
      _ = (K - 1) * (ε / K) := by unfold K; ring
      _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_right (by linarith) q
      _ = ε := by field_simp
  have h3 := abs_sub_abs_le_abs_sub (∫ σ, X σ * (moved s γ F σ * Z σ) ∂ν.toMeasure)
    (∫ σ, X' σ * (moved s γ F' σ * Z' σ) ∂ν.toMeasure)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
