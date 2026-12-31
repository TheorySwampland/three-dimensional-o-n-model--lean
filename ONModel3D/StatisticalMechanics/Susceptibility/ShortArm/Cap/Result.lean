module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Definition
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cap.Penalty
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cap.Scale
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Continuous
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Density
import Mathlib.Tactic

/-! Concentration under the strong wall field is uniform in all allowed
exterior fields and wirings. No empty-axis assumption is needed. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cap

open Filter MeasureTheory
open ExternalField (Profile)
open LeeYang (mean prior)
open Clamp (action good)

variable {N : ℕ+} {β h : ℝ} {j : Fin N}

private theorem partition_lower {n r D : ℕ} {K : Type} [Fintype K] {w : Profile N}
    {J : K → ↥(box r) → ℝ} (hβ : 0 < β) (hw : Clamp.Data β j h r w J)
    (a : Fin N) (hn : 0 < n)
    (hv : Real.exp ((box r).card * (-((D:ℝ)*n))) ≤ (prior ↥(box r) N).real (narrow j n r)) :
    Real.exp ((box r).card * (-((D:ℝ)*n)) + (peak n r - (box r).card * (budget N β h + 1))) ≤
      LeeYang.partition (action β a j n r w J) := by
  let C := Real.exp (peak n r - (box r).card * (budget N β h + 1))
  have hm := narrow_measurable j n r
  have hu := Clamp.continuous_action β a j n r w J
  rw [Real.exp_add]
  refine (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le).trans ?_
  have he : (prior ↥(box r) N).real (narrow j n r) * C =
      ∫ σ, (narrow j n r).indicator (fun _ => C) σ ∂prior ↥(box r) N := by
    rw [integral_indicator_const _ hm, smul_eq_mul]
  rw [he,LeeYang.partition]
  refine integral_mono ((integrable_const C).indicator hm)
    (hu.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)) fun σ => ?_
  by_cases hs : σ ∈ narrow j n r
  · rw [Set.indicator_of_mem hs]
    exact Real.exp_le_exp.mpr (action_lower hβ hw a hn hs)
  rw [Set.indicator_of_notMem hs]
  exact (Real.exp_pos _).le

theorem bound (hβ : 0 < β) (j : Fin N) (h : ℝ) (P : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≤ r → r ≤ n^8 →
      ∀ (K : Type) [Fintype K] (a : Fin N) (w : Profile N) (J : K → ↥(box r) → ℝ),
        Clamp.Data β j h r w J →
          mean (action β a j n r w J) ((good j n r)ᶜ.indicator (fun _ => 1)) ≤ 1/(n:ℝ)^P := by
  obtain ⟨D,hD⟩ := volume N
  filter_upwards [hD, scale (budget_nonneg N hβ h) D P, eventually_gt_atTop 0]
    with n hv hd hn r _ hr K _ a w J hw
  have hu := Clamp.continuous_action β a j n r w J
  have hz := partition_lower hβ hw a hn (hv j r)
  have hc := hd r hr
  rw [Clamp.density_event]
  refine (integral_mono ((Clamp.density_integrable hu).indicator
    (Clamp.good_measurable j n r).compl) (integrable_const (Real.exp (-((P:ℝ)*n)))) ?_).trans ?_
  · intro σ
    by_cases hs : σ ∈ (good j n r)ᶜ
    · rw [Set.indicator_of_mem hs, Clamp.density, div_le_iff₀ (LeeYang.partition_pos hu)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le)
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [action_upper hβ hw a hn (σ := σ) hs, hc]
    rw [Set.indicator_of_notMem hs]
    exact (Real.exp_pos _).le
  rw [integral_const, probReal_univ, one_smul]
  exact exp_neg_le hn P

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cap
