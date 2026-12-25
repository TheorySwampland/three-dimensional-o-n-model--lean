module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Regular
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Tower
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Marginal
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Attach

/-! The law of the lattice spins under the action with pendants, and its regularity for the
coordinates and the weights of the pendant projections. See
research/critical-state/work/moderate.md, sections 一 to 三. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {a b : Fin N} (hab : a ≠ b) {β s h : ℝ} {k : ℕ}

/-- The restriction to the lattice spins. -/
def lower {T : Type} (σ : Vertex T → Spin N) (x : T) : Spin N := σ (.inl x)

theorem continuous_lower {T : Type} : Continuous (lower (N := N) (T := T)) :=
  continuous_pi fun x => continuous_apply (Sum.inl x)

theorem continuous_dyadicAction (β : ℝ) (a b : Fin N) (k : ℕ) (s h : ℝ) :
    Continuous (dyadicAction β a b k s h) :=
  Anisotropy.continuous_pendantAction β (dyadicProjection k) a b s h

/-- The law of the lattice spins. -/
def lattice (β : ℝ) (a b : Fin N) (k : ℕ) (s h : ℝ) : Measure (DyadicTorus k → Spin N) :=
  (law (dyadicAction β a b k s h)).map lower

instance lattice_probability : IsProbabilityMeasure (lattice β a b k s h) := by
  have := law_probability (continuous_dyadicAction β a b k s h)
  exact (Measure.isProbabilityMeasure_map_iff continuous_lower.measurable.aemeasurable).mpr this

theorem integral_lattice {G : (DyadicTorus k → Spin N) → ℝ} (hG : Continuous G) :
    ∫ ω, G ω ∂lattice β a b k s h = mean (dyadicAction β a b k s h) fun σ => G (lower σ) := by
  rw [mean_eq_integral]
  exact integral_map continuous_lower.measurable.aemeasurable hG.aestronglyMeasurable

/-- The one-site readings of the estimate. -/
def readings : Set (Spin N → ℝ) :=
  {F | (∃ c : Fin N, F = fun s => s.val c) ∨ ∃ z : Disc a b, F = density hab z}

theorem density_mem (z : Disc a b) : density hab z ∈ readings hab := .inr ⟨z, rfl⟩

theorem coordinate_mem (c : Fin N) : (fun s : Spin N => s.val c) ∈ readings hab := .inl ⟨c, rfl⟩

theorem continuous_joint_density : Continuous fun p : Disc a b × Spin N => density hab p.1 p.2 := by
  have h1 : Continuous fun q : (Disc a b × Spin N) × Circle => joinSpin hab (q.1.1, q.2) :=
    (continuous_joinSpin hab).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have h2 : Continuous fun q : (Disc a b × Spin N) × Circle =>
      Real.exp (inner ℝ q.1.2.val (joinSpin hab (q.1.1, q.2)).val) :=
    ((continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).inner (𝕜 := ℝ)
      (continuous_subtypeVal.comp h1)).rexp
  change Continuous fun p : Disc a b × Spin N =>
    ∫ x : Circle, Real.exp (inner ℝ p.2.val (joinSpin hab (p.1, x)).val) ∂XY.uniform
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := XY.uniform) (f := fun (p : Disc a b × Spin N)
      (x : Circle) => Real.exp (inner ℝ p.2.val (joinSpin hab (p.1, x)).val)) h2 isCompact_univ

theorem density_nonneg (z : Disc a b) (u : Spin N) : 0 ≤ density hab z u :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem density_le (z : Disc a b) (u : Spin N) : density hab z u ≤ Real.exp 1 := by
  have hc : Continuous fun x : Circle =>
      Real.exp (inner ℝ u.val (joinSpin hab (z, x)).val) :=
    (continuous_const.inner (𝕜 := ℝ) (continuous_subtypeVal.comp ((continuous_joinSpin hab).comp
      (continuous_const.prodMk continuous_id)))).rexp
  refine (integral_mono (integrable_continuous hc) (integrable_const (Real.exp 1)) fun x =>
    Real.exp_le_exp.mpr ?_).trans (by simp)
  exact (abs_le.mp (Compare.abs_inner_le_one u (joinSpin hab (z, x)))).2

theorem continuous_density (z : Disc a b) : Continuous (density hab z) := by
  have h1 : Continuous fun u : Spin N => (z, u) := Continuous.prodMk_right z
  have h2 := Continuous.comp (g := fun p : Disc a b × Spin N => density hab p.1 p.2)
    (continuous_joint_density hab) h1
  exact h2

theorem continuous_reading {F : Spin N → ℝ} (hF : F ∈ readings hab) : Continuous F := by
  rcases hF with ⟨c, rfl⟩ | ⟨z, rfl⟩
  · exact Anisotropy.continuous_value c
  · exact continuous_density hab z

/-- The variance of the spatial mean. -/
def ripple (N : ℕ+) (k : ℕ) (h : ℝ) : ℝ :=
  (3 * Real.exp 1 ^ 2) ^ 2 / (Compare.floor N * h * Fintype.card (DyadicTorus k))

theorem ripple_nonneg (hh : 0 ≤ h) : 0 ≤ ripple N k h := by
  have := Compare.floor_pos N
  unfold ripple
  positivity

/-- The variance of the total of a reading over the lattice spins. -/
theorem total_variance_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
    {F : Spin N → ℝ} (hF : F ∈ readings hab) :
    covariance (dyadicAction β a b k s h) (fun σ => ∑ x, F (σ (.inl x)))
        (fun σ => ∑ x, F (σ (.inl x))) ≤
      (3 * Real.exp 1 ^ 2) ^ 2 * (Fintype.card (DyadicTorus k) / (Compare.floor N * h)) := by
  have hf := Compare.floor_pos N
  have h0 : 0 ≤ Fintype.card (DyadicTorus k) / (Compare.floor N * h) := by positivity
  have h1 : 1 ≤ (3 * Real.exp 1 ^ 2) ^ 2 := by
    have h3 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h4 : 1 ≤ 3 * Real.exp 1 ^ 2 := by nlinarith
    exact one_le_pow₀ h4
  have h2 := le_mul_of_one_le_left h0 h1
  rcases hF with ⟨c, rfl⟩ | ⟨z, rfl⟩
  · refine le_trans ?_ h2
    by_cases hc : c = b
    · subst hc
      have hH := continuous_dyadicAction β a c k s h
      have hv (x : DyadicTorus k) : Continuous fun σ : Vertex (DyadicTorus k) → Spin N =>
          (σ (.inl x)).val c := (Anisotropy.continuous_value c).comp (continuous_apply _)
      have := law_probability hH
      have h3 : mean (dyadicAction β a c k s h) (fun σ => (∑ x, (σ (.inl x)).val c) *
          ∑ x, (σ (.inl x)).val c) = ∑ x, ∑ y, mean (dyadicAction β a c k s h)
            fun σ => (σ (.inl x)).val c * (σ (.inl y)).val c := by
        simp only [mean_eq_integral, Finset.sum_mul_sum]
        have hi (x y : DyadicTorus k) : Integrable (fun σ : Vertex (DyadicTorus k) → Spin N =>
            (σ (.inl x)).val c * (σ (.inl y)).val c) (law (dyadicAction β a c k s h)) :=
          integrable_continuous ((hv x).mul (hv y))
        rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
        exact Finset.sum_congr rfl fun x _ => integral_finsetSum _ fun y _ => hi x y
      rw [covariance, h3]
      have h4 := Finset.sum_le_sum fun (x : DyadicTorus k) (_ : x ∈ Finset.univ) =>
        Compare.dyadic_row_le hab hβ hs k hs1 hh hh1 x
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div] at h4
      linarith [mul_self_nonneg (mean (dyadicAction β a c k s h)
        fun σ => ∑ x, (σ (.inl x)).val c)]
    · exact Compare.dyadic_lattice_variance_le hab hβ hs k hs1 hh hh1 hc
  · exact Compare.dyadic_density_variance_le hab hβ hs k hs1 hh hh1 z

/-- The law of the lattice spins is regular with a constant which depends only on the
coupling. -/
theorem exists_regular (hβ : 0 < β) : ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (s h : ℝ), 0 ≤ s → s ≤ 1 →
    0 < h → h ≤ 1 → Regular (lattice β a b k s h) (readings hab) C (ripple N k h) := by
  obtain ⟨C, hC, h1, h2⟩ := Domination.domination hβ hab
  refine ⟨C, hC, fun k s h hs hs1 hh hh1 => ⟨fun F hF => continuous_reading hab hF, ?_, ?_, ?_⟩⟩
  · rintro F (⟨c, rfl⟩ | ⟨z, rfl⟩) u
    · exact (Anisotropy.abs_value_le c u).trans (by norm_num)
    · rw [abs_of_nonneg (density_nonneg hab z u)]
      exact (density_le hab z u).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  · intro F hF g
    have hc := continuous_reading hab hF
    have hd : Dominated β F C := by
      rcases hF with ⟨c, rfl⟩ | ⟨z, rfl⟩
      exacts [h1 c, h2 z]
    have h3 : Continuous fun ω : DyadicTorus k → Spin N => Real.exp (∑ e, g e *
        (F (ω e.1) - F (ω (Large.target (dyadicProjection k) e)))) :=
      (continuous_finsetSum _ fun e _ => continuous_const.mul
        ((continuous_site hc _).sub (continuous_site hc _))).rexp
    exact (integral_lattice h3).trans_le (Domination.mean_exp_edge_le a b k s h hc hd g)
  · intro F hF
    have hc := continuous_reading hab hF
    have hv := total_variance_le (k := k) hab hβ.le hs hs1 hh hh1 hF
    have hH := continuous_dyadicAction β a b k s h
    have hG : Continuous fun ω : DyadicTorus k → Spin N => ∑ y, F (ω y) :=
      continuous_finsetSum _ fun y _ => continuous_site hc y
    set q : ℝ := (Fintype.card (DyadicTorus k) : ℝ)⁻¹ with hq
    set m := ∫ ω, ∑ y, F (ω y) ∂lattice β a b k s h with hm
    have h3 (ω : DyadicTorus k → Spin N) : (q * ∑ y, F (ω y) - q * m) ^ 2 =
        q ^ 2 * ((∑ y, F (ω y)) * ∑ y, F (ω y)) + (-(2 * q ^ 2 * m)) * (∑ y, F (ω y)) +
          q ^ 2 * m ^ 2 * 1 + 0 * 0 := by ring
    have h4 : ∫ ω, (q * ∑ y, F (ω y) - q * m) ^ 2 ∂lattice β a b k s h =
        q ^ 2 * covariance (dyadicAction β a b k s h) (fun σ => ∑ x, F (σ (.inl x)))
          (fun σ => ∑ x, F (σ (.inl x))) := by
      have h5 := integral_combine (ν := lattice β a b k s h) ((hG.mul hG).const_mul (q ^ 2)) hG
        (continuous_const (y := (1 : ℝ))) (continuous_const (y := (0 : ℝ)))
          (-(2 * q ^ 2 * m)) (q ^ 2 * m ^ 2) 0
      have h6 : ∫ ω, (∑ y, F (ω y)) * ∑ y, F (ω y) ∂lattice β a b k s h =
          mean (dyadicAction β a b k s h) fun σ => (∑ x, F (σ (.inl x))) * ∑ x, F (σ (.inl x)) :=
        integral_lattice (hG.mul hG)
      have h7 : m = mean (dyadicAction β a b k s h) fun σ => ∑ x, F (σ (.inl x)) :=
        integral_lattice hG
      simp only [h3]
      refine h5.trans ?_
      rw [integral_const_mul, ← hm]
      simp only [Pi.mul_apply, h6, covariance, ← h7, integral_const, probReal_univ, one_smul]
      ring
    rw [integral_const_mul, ← hm, h4]
    refine (mul_le_mul_of_nonneg_left hv (sq_nonneg q)).trans_eq ?_
    have hn : (Fintype.card (DyadicTorus k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hf := (Compare.floor_pos N).ne'
    have hh' := hh.ne'
    rw [ripple, hq]
    field_simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
