module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Spread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The properties of a window at a large scale which enter the budget: it does
not read the box, it is bounded by a power of the scale, and its predictions
from the half-space and from the smallest admissible set differ by `O(ε)`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory
open Markov (level lower upper mirror reindex)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- A reading at one scale with the constants of its window. -/
structure IsGood (ν : ProbabilityMeasure (SpinConfiguration N)) (F : SpinConfiguration N → ℝ)
    (C ε : ℝ) (R : ℕ) : Prop where
  continuous : Continuous F
  left : DependsOn F {x | x 0 < 0}
  sup : ∀ σ, |F σ| ≤ C * (R:ℝ) ^ (3/2 : ℝ)
  energy : ∫ σ, F σ ^ 2 ∂ν.toMeasure ≤ C
  spread : gain ν F (upper 0 0) - gain ν F (inner (extent R) (inset ε R)) ≤ C * ε

theorem IsGood.exterior {F : SpinConfiguration N → ℝ} {C ε : ℝ} {R M : ℕ} (h : IsGood ν F C ε R)
    {S : Finset Site} (hS : S ⊆ outer M) : DependsOn F ((S : Set Site)ᶜ) :=
  h.left.mono fun x hx hc => by
    have h0 : x 0 < 0 := hx
    have h1 := (rim_le_iff.mp (mem_outer.mp (hS hc))).1
    omega

theorem exists_good (hβ : 0 < β) (h : IsPhase β ν) (hp : PatchBound ν)
    {F : ℕ → SpinConfiguration N → ℝ} (hF : IsWindow ν F) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop, IsGood ν (F R) C ε R := by
  obtain ⟨c, hc, Cp, hprobe⟩ := hF.probe
  obtain ⟨Ce, henergy⟩ := hF.energy
  obtain ⟨Cm, hmod⟩ := hF.modulus
  obtain ⟨Ca, hpatch⟩ := hp
  let C := 1 + |Cp| + |Ce| + 2 * (|Cm| + |Ce|)
  have hC1 : 1 ≤ C := by
    have := abs_nonneg Cp; have := abs_nonneg Ce; have := abs_nonneg Cm
    change 1 ≤ 1 + |Cp| + |Ce| + 2 * (|Cm| + |Ce|)
    linarith
  refine ⟨C, hC1, fun ε hε => ?_⟩
  have hε0 := hε.1
  filter_upwards [hprobe, henergy, hmod, eventually_inset_le hε, eventually_inset_box hε,
    eventually_mul_le_extent (6 * (1 + |Cp|) + 26), eventually_cube_le (4 * |Ca| * Cp ^ 2 / ε),
    eventually_ge_atTop 1, eventually_ge_atTop ⌈3 / c⌉₊, eventually_ge_atTop ⌈1 / ε⌉₊]
    with R hP hE hM hn hbox hlong hcube h1 hRc hRε
  let M := extent R
  let n := inset ε R
  let D := M / 2
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast h1
  have hR0 : (0:ℝ) < R := one_pos.trans_le hR1
  have hcR : 3 ≤ c * R := by
    have h2 := (Nat.ceil_le.mp hRc)
    rwa [div_le_iff₀ hc, mul_comm] at h2
  have hεR : 1 ≤ ε * R := by
    have h2 := (Nat.ceil_le.mp hRε)
    rwa [div_le_iff₀ hε0, mul_comm] at h2
  have hnR : (n:ℝ) ≤ R := by exact_mod_cast hn
  have hDM : (M:ℝ) ≤ 2 * D + 1 := by
    have : M ≤ 2 * D + 1 := by omega
    exact_mod_cast this
  have hcR' := hP.continuous
  have hleft : DependsOn (F R) {x | x 0 < 0} := hP.dependsOn.mono fun x hx => by
    have h2 : (x 0 : ℝ) < 0 := by linarith only [hx.1, hcR]
    exact_mod_cast h2
  have hCp : 0 ≤ |Cp| := abs_nonneg _
  have hD12 : 12 ≤ D := by
    have h2 : (26:ℝ) ≤ M := by nlinarith only [hlong, hR1, hCp]
    have h3 : 26 ≤ M := by exact_mod_cast h2
    omega
  have hD0 : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  refine ⟨hcR', hleft, fun σ => (hP.abs_le σ).trans (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg hR0.le _)), hE.trans ?_, ?_⟩
  · have := le_abs_self Cp; have := abs_nonneg Ce; have := abs_nonneg Cm
    change Cp ≤ 1 + |Cp| + |Ce| + 2 * (|Cm| + |Ce|)
    linarith
  · have := le_abs_self Ce; have := abs_nonneg Cm
    change Ce ≤ 1 + |Cp| + |Ce| + 2 * (|Cm| + |Ce|)
    linarith
  -- the two planes
  have hlow : DependsOn (F R) (lower 0 0) := hleft.mono fun x hx => by
    have h0 : x 0 < 0 := hx
    exact h0.le
  have ht : (0:ℝ) < (n + 1) / R := by positivity
  have s1 := gain_level_sub_le hβ h hcR' hlow ht (a := |Cm|) (b := |Ce|)
    ((hM n hn).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)))
    (hE.trans (le_abs_self _))
  have s2 : ((n:ℝ) + 1) / R ≤ 3 * ε := by
    rw [div_le_iff₀ hR0]
    have h2 := inset_lt hε0 R
    change (n:ℝ) < _ at h2
    linarith only [h2, hεR]
  -- the square in the second plane
  have hpr : IsProbe {x | x 0 ≤ (n:ℤ) - 3 ∧ 3 * ((n:ℤ) - x 0) ≤ D ∧ 3 * |x 1| ≤ D ∧ 3 * |x 2| ≤ D}
      (Cp * (R:ℝ) ^ (3/2 : ℝ)) (F R) := hP.enlarge fun x hx => by
    have hb (i : Fin 3) : |(x i : ℝ)| ≤ |Cp| * R :=
      (hx.2 i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hR0.le)
    have hbig : 3 * ((1 + |Cp|) * R) ≤ D := by nlinarith only [hlong, hDM, hR1, hCp]
    have h0 := (abs_le.mp (hb 0)).1
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h2 : (x 0 : ℝ) ≤ (n:ℝ) - 3 := by
        linarith only [hx.1, hcR, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      exact_mod_cast h2
    · have h2 : 3 * ((n:ℝ) - x 0) ≤ D := by linarith only [h0, hnR, hbig]
      exact_mod_cast h2
    · have h2 : 3 * |(x 1 : ℝ)| ≤ D := by linarith only [hb 1, hbig, hR0]
      exact_mod_cast h2
    · have h2 : 3 * |(x 2 : ℝ)| ≤ D := by linarith only [hb 2, hbig, hR0]
      exact_mod_cast h2
  have s3 := sub_gain_patch hcR' (hpatch n D _ (F R) hD12 hpr)
  have s4 : Ca / D * (Cp * (R:ℝ) ^ (3/2 : ℝ)) ^ 2 ≤ ε := by
    have h2 : ((R:ℝ) ^ (3/2 : ℝ)) ^ 2 = (R:ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le, ← Real.rpow_natCast]
      norm_num
    rw [mul_pow, h2, div_mul_eq_mul_div, div_le_iff₀ hD0]
    rw [div_mul_eq_mul_div, div_le_iff₀ hε0] at hcube
    have h3 : Ca * (Cp ^ 2 * (R:ℝ) ^ 3) ≤ |Ca| * (Cp ^ 2 * (R:ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have h4 : (M:ℝ) * ε ≤ (4 * D) * ε := by
      refine mul_le_mul_of_nonneg_right ?_ hε0.le
      have : (1:ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
      linarith only [hDM, this]
    change _ ≤ (M:ℝ) * ε at hcube
    linarith only [h3, h4, hcube]
  have s5 := gain_upper hβ h hcR' 0 hlow
  have s6 := gain_mono (ν := ν) hcR' (patch_subset_inner (M := M) (n := n) hbox)
  have s7 : (|Cm| + |Ce|) / 2 * ((n + 1) / R) ≤ (|Cm| + |Ce|) / 2 * (3 * ε) :=
    mul_le_mul_of_nonneg_left s2 (by positivity)
  rw [s5]
  change _ ≤ (1 + |Cp| + |Ce| + 2 * (|Cm| + |Ce|)) * ε
  have s8 : 0 ≤ (|Cp| + |Ce| + (|Cm| + |Ce|) / 2) * ε := by positivity
  linarith only [s1, s3, s4, s6, s7, s8]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
