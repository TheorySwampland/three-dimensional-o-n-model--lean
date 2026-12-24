module

public import ONModel3D.Definition
import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Boundary
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The uniform mass of a small height on the sphere is at most linear in the
height, for every number of components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal Pointwise

variable {N : ℕ+}

private theorem cap_axis (N : ℕ+) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
    (sphereLaw N).real {s | |s.val ⟨0, N.pos⟩| < t} ≤ C * t := by
  let i₀ : Fin N := ⟨0, N.pos⟩
  let S := (volume : Measure (SpinSpace N)).toSphere
  let c : ℝ≥0∞ := (S univ)⁻¹ * (Module.finrank ℝ (SpinSpace N) * 2^(N:ℕ))
  let _ : Nonempty (Fin (N : ℕ)) := ⟨i₀⟩
  have hc : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (mt Measure.measure_univ_eq_zero.mp
    (Measure.toSphere_ne_zero _))) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
  have key (t : ℝ) (ht : 0 < t) : sphereLaw N {s | |s.val i₀| < t} ≤ c * ENNReal.ofReal t := by
    have hm : MeasurableSet {s : Spin N | |s.val i₀| < t} :=
      (isOpen_lt (((EuclideanSpace.proj i₀).continuous.comp continuous_subtypeVal).abs)
        continuous_const).measurableSet
    let W (i : Fin N) : Set ℝ := if i = i₀ then Ioo (-t) t else Icc (-1) 1
    have hsub : Ioo (0:ℝ) 1 • ((↑) '' {s : Spin N | |s.val i₀| < t}) ⊆
        (WithLp.ofLp ⁻¹' (Set.univ.pi W) : Set (SpinSpace N)) := by
      rintro _ ⟨r, hr, _, ⟨s, hs, rfl⟩, rfl⟩ i _
      have h1 (j : Fin N) : |(r • s.val) j| ≤ |s.val j| := by
        change |r * s.val j| ≤ _
        rw [abs_mul, abs_of_pos hr.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hr.2.le
      by_cases hi : i = i₀
      · subst hi
        simp only [W, ite_true]
        exact abs_lt.mp ((h1 _).trans_lt hs)
      · simp only [W, ite_eq_right hi]
        refine abs_le.mp ((h1 i).trans ?_)
        exact (PiLp.norm_apply_le s.val i).trans (norm_eq_of_mem_sphere s).le
    have hvol : volume (WithLp.ofLp ⁻¹' (Set.univ.pi W) : Set (SpinSpace N)) ≤
        2^(N:ℕ) * ENNReal.ofReal t := by
      rw [(PiLp.volume_preserving_ofLp (Fin N)).measure_preimage (MeasurableSet.univ_pi fun i => by
        simp only [W]; split; exacts [measurableSet_Ioo, measurableSet_Icc]).nullMeasurableSet,
        volume_pi_pi]
      have h2 (i : Fin N) : volume (W i) ≤ 2 * if i = i₀ then ENNReal.ofReal t else 1 := by
        simp only [W]
        split
        · rw [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_ofNat]
        · rw [Real.volume_Icc]
          norm_num
      refine (Finset.prod_le_prod fun i _ => h2 i).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_ite_eq' Finset.univ i₀, ite_eq_left (Finset.mem_univ _)]
    rw [sphereLaw, smul_apply, smul_eq_mul, Measure.toSphere_apply' _ hm]
    refine (mul_le_mul_right (mul_le_mul_right ((measure_mono hsub).trans hvol) _) _).trans_eq ?_
    simp only [c, S, mul_assoc]
  refine ⟨c.toReal + 1, by positivity, fun t ht => ?_⟩
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top) (key t ht)).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le]
  exact mul_le_mul_of_nonneg_right (by linarith) ht.le

/-- The mass of the heights below t along any axis is at most linear in t. -/
theorem exists_cap (N : ℕ+) : ∃ C : ℝ, 0 < C ∧ ∀ (v : Spin N) (t : ℝ), 0 < t →
    (sphereLaw N).real {s | |⟪v.val, s.val⟫_ℝ| < t} ≤ C * t := by
  obtain ⟨C, hC, h⟩ := cap_axis N
  refine ⟨C, hC, fun v t ht => ?_⟩
  obtain ⟨U, rfl⟩ := ExternalField.Recovery.exists_rotation
    (ExternalField.unit ⟨0, N.pos⟩ : Spin N) v
  refine le_trans (le_of_eq ?_) (h t ht)
  have he : {s : Spin N | |s.val ⟨0, N.pos⟩| < t} = PhaseDiagram.rotateSpin U ⁻¹'
      {s | |⟪(PhaseDiagram.rotatePoint U (ExternalField.unit ⟨0, N.pos⟩)).val, s.val⟫_ℝ| < t} := by
    ext s
    change _ ↔ |⟪U (EuclideanSpace.single _ (1:ℝ)), U s.val⟫_ℝ| < t
    rw [U.inner_map_map, EuclideanSpace.inner_single_left, map_one, one_mul]
    rfl
  rw [he]
  exact congrArg ENNReal.toReal ((PhaseDiagram.rotateSpin_measurePreserving U).measure_preimage_emb
    (PhaseDiagram.rotateSpin U).measurableEmbedding _).symm

/-- The inverse square root of a height, cut off below the level `4 ^ (-n)`. -/
def level (n : ℕ) (t : ℝ) : ℝ := (√(max |t| ((1/4) ^ n)))⁻¹

theorem level_pos (n : ℕ) (t : ℝ) : 0 < level n t :=
  inv_pos.mpr (Real.sqrt_pos.mpr (lt_max_of_lt_right (by positivity)))

theorem continuous_level (n : ℕ) : Continuous (level n) :=
  ((continuous_abs.max continuous_const).sqrt).inv₀ fun t =>
    (Real.sqrt_pos.mpr (lt_max_of_lt_right (by positivity))).ne'

private theorem level_succ (n : ℕ) (t : ℝ) :
    level (n+1) t ≤ level n t + 2 ^ (n+1) * {s | |s| < (1/4:ℝ) ^ n}.indicator 1 t := by
  have h4 : (0:ℝ) < (1/4) ^ n := by positivity
  by_cases h : |t| < (1/4) ^ n
  · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
    refine le_add_of_nonneg_of_le (level_pos n t).le ?_
    rw [level]
    refine inv_le_of_inv_le₀ (by positivity) (Real.le_sqrt_of_sq_le ?_)
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    rw [inv_pow, ← pow_mul, mul_comm (n+1), pow_mul, one_div, inv_pow]
    norm_num
  · rw [Set.indicator_of_notMem h, mul_zero, add_zero, level, level]
    have h' := not_lt.mp h
    rw [max_eq_left h', max_eq_left ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
      n.le_succ).trans h')]

/-- The inverse square root of a height is integrable, uniformly in the cutoff. -/
theorem exists_level (N : ℕ+) : ∃ B : ℝ, 1 ≤ B ∧ ∀ (v : Spin N) (n : ℕ),
    ∫ s, level n ⟪v.val, s.val⟫_ℝ ∂sphereLaw N ≤ B := by
  obtain ⟨C, hC, h⟩ := exists_cap N
  have hc (v : Spin N) : Continuous fun s : Spin N => ⟪v.val, s.val⟫_ℝ :=
    continuous_const.inner continuous_subtypeVal
  have hb (v : Spin N) (n : ℕ) :
      ∫ s, level n ⟪v.val, s.val⟫_ℝ ∂sphereLaw N ≤ 1 + 4 * C * (1 - (1/2) ^ n) := by
    induction n with
    | zero =>
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by simp))
      have hl (s : Spin N) : level 0 ⟪v.val, s.val⟫_ℝ = 1 := by
        have : |⟪v.val, s.val⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm _ _).trans_eq (by
          rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul])
        rw [level, pow_zero, max_eq_right this, Real.sqrt_one, inv_one]
      simp only [hl, integral_const, probReal_univ, one_smul]
    | succ n ih =>
      have hm : MeasurableSet {s : Spin N | |⟪v.val, s.val⟫_ℝ| < (1/4:ℝ) ^ n} :=
        (isOpen_lt (hc v).abs continuous_const).measurableSet
      have hi (n : ℕ) : Integrable (fun s : Spin N => level n ⟪v.val, s.val⟫_ℝ) (sphereLaw N) :=
        ((continuous_level n).comp (hc v)).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hj : Integrable (fun s : Spin N => (2:ℝ) ^ (n+1) *
          {s : Spin N | |⟪v.val, s.val⟫_ℝ| < (1/4:ℝ) ^ n}.indicator 1 s) (sphereLaw N) :=
        ((integrable_const (1:ℝ)).indicator hm).const_mul _
      refine (integral_mono (hi _) ((hi n).add hj) fun s => level_succ n _).trans ?_
      rw [integral_add' (hi n) hj, integral_const_mul, integral_indicator_one hm]
      have h1 := mul_le_mul_of_nonneg_left (h v ((1/4) ^ n) (by positivity))
        (by positivity : (0:ℝ) ≤ 2 ^ (n+1))
      have h2 : (2:ℝ) ^ (n+1) * (C * (1/4) ^ n) = 4 * C * ((1/2) ^ n - (1/2) ^ (n+1)) := by
        rw [show (1/4:ℝ) = 1/2 * (1/2) by norm_num, mul_pow, pow_succ, pow_succ]
        have : (2:ℝ) ^ n * (1/2) ^ n = 1 := by rw [← mul_pow]; norm_num
        linear_combination (2 * C * (1/2) ^ n) * this
      linarith only [ih, h1, h2]
  refine ⟨1 + 4 * C, by linarith only [hC], fun v n => (hb v n).trans ?_⟩
  have : (0:ℝ) ≤ (1/2) ^ n := by positivity
  nlinarith only [this, hC]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
