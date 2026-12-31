module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Separate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Divide by one plus the norm, prove convergence of the normalized sequence on a compact ball, then invert the normalization. This removes the need for a bound on the low coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Filter Finset Module
open scoped Topology Classical

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {f : I → ℕ → E →ₗ[ℝ] ℝ} {g : I → E →ₗ[ℝ] ℝ} {z : ℕ → E}

theorem separated_motion (h : ∀ i x, Tendsto (fun n => f i n x) atTop (𝓝 (g i x)))
    (hg : ∀ x, (∀ i, g i x = 0) → x = 0)
    (hz : ∀ i, Tendsto (fun n => f i n (z n)) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 0) := by
  let c (n) := (1+‖z n‖)⁻¹
  let y (n) := c n • z n
  have hc (n) : 0 < c n := by unfold c; positivity
  have hu (n) : c n ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg _))
  have he (n) : ‖y n‖ = 1-c n := by
    rw [show y n = c n • z n from rfl,norm_smul,Real.norm_of_nonneg (hc n).le]
    have h₀ : 0 < 1+‖z n‖ := by positivity
    unfold c
    field_simp
    ring
  have hy : Tendsto y atTop (𝓝 0) := by
    refine bounded_separation h hg (fun n => (he n).trans_le (sub_le_self _ (hc n).le)) ?_
    intro i
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp (hz i))
    rw [show y n = c n • z n from rfl,map_smul,norm_smul,Real.norm_of_nonneg (hc n).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu n)
  have hv : Tendsto c atTop (𝓝 1) := by
    have hh := tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ)) |>.sub hy.norm
    rw [norm_zero,sub_zero] at hh
    exact hh.congr fun n => by rw [he,sub_sub_cancel]
  have hh := (hv.inv₀ one_ne_zero).smul hy
  rw [smul_zero] at hh
  exact hh.congr fun n => inv_smul_smul₀ (hc n).ne' (z n)

theorem quotient_motion (h : ∀ i x, Tendsto (fun n => f i n x) atTop (𝓝 (g i x)))
    (hn : ∀ i, ∀ᶠ n in atTop, ∀ x, (∀ j, g j x = 0) → f i n x = 0)
    (hz : ∀ i, Tendsto (fun n => f i n (z n)) atTop (𝓝 0)) (i : I) :
    Tendsto (fun n => g i (z n)) atTop (𝓝 0) := by
  let U := LinearMap.ker (LinearMap.pi g)
  obtain ⟨W,hw⟩ := U.exists_isCompl
  let y (n) := W.projectionOnto U hw.symm (z n)
  have hy (n) (j : I) : g j (z n - (y n : E)) = 0 :=
    congrFun (show LinearMap.pi g (z n - (y n : E)) = 0 from
      Submodule.sub_projection_mem hw.symm (z n)) j
  have h₀ : Tendsto y atTop (𝓝 0) := by
    refine separated_motion (f := fun i n => (f i n).comp W.subtype)
      (g := fun j => (g j).comp W.subtype) (fun j x => h j x) ?_ ?_
    · intro x hx
      have hx' : (x : E) ∈ U := show LinearMap.pi g (x : E) = 0 from funext hx
      rw [← Submodule.projectionOnto_apply_eq_zero_iff hw.symm,
        Submodule.projectionOnto_apply_left] at hx'
      exact hx'
    intro j
    refine (hz j).congr' ?_
    filter_upwards [hn j] with n hn'
    have he := hn' _ (hy n)
    rw [map_sub,sub_eq_zero] at he
    exact he
  have hg := (((g i).comp W.subtype).continuous_of_finiteDimensional.tendsto _).comp h₀
  rw [map_zero] at hg
  exact hg.congr fun n => (sub_eq_zero.mp ((map_sub (g i) _ _).symm.trans (hy n i))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
