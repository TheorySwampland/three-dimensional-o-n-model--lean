module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity.Profile

/-! A finite-graph bound for integrability. Differentiating a single exponential perturbation against a Lipschitz estimate in the ordinary strengths gives a factor of the perturbed strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity

open Finset MeasureTheory Real
open Four.Stream (Graph Base Snapshot Profile Table)
open Rotation (turn snapshot rate U W)
open PhaseDiagram
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

open Filter
open Moderate.Exchange (tableGain)
open Arrow (scale slope)

variable {V E : Type} [Fintype E] [DecidableEq E] {J : E → ℝ} {B : ℝ}

theorem scale_near (hJ : 0 ≤ J) (hB : ∀ e, J e ≤ B) (i : E) :
    ∀ᶠ z in 𝓝 (0:ℝ), scale J (Pi.single i 1) z ∈ Set.Icc 0 (fun _ => B + 1) := by
  have he (e : E) : ∀ᶠ z in 𝓝 (0:ℝ), scale J (Pi.single i 1) z e < B + 1 := by
    have hc : Continuous (fun z => scale J (Pi.single i 1) z e) :=
      continuous_const.mul (continuous_id.mul continuous_const).rexp
    refine hc.continuousAt.eventually (gt_mem_nhds ?_)
    simp only [Arrow.scale_zero]
    exact (hB e).trans_lt (lt_add_one _)
  filter_upwards [eventually_all.mpr he] with z hz
  exact ⟨Arrow.scale_nonneg hJ _ _,fun e => (hz e).le⟩

theorem scale_diff (hJ : 0 ≤ J) (i : E) {z : ℝ} (hz : |z| ≤ 1) :
    ‖scale J (Pi.single i 1) z - J‖ ≤ 2 * J i * ‖z‖ := by
  have hp : 0 ≤ J i := hJ i
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e => ?_
  rw [Pi.sub_apply, scale]
  by_cases he : e = i
  · subst e
    rw [Pi.single_eq_same, mul_one, ← mul_sub_one, norm_mul, Real.norm_of_nonneg hp,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (abs_exp_sub_one_le hz) hp).trans_eq (by ring)
  rw [Pi.single_eq_of_ne he, mul_zero, exp_zero, mul_one, sub_self, norm_zero]
  positivity

variable [Fintype V] [DecidableEq V]

theorem slope_bound (u v : E → V) (t : E → ℝ) (B : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ J : E → ℝ, 0 ≤ J → (∀ e, J e ≤ B) →
      ∀ i, |slope u v J t i| ≤ L * J i := by
  let S : Set (E → ℝ) := Set.Icc 0 (fun _ => B+1)
  obtain ⟨M,hM⟩ := Swing.table_lipschitz u v t (J := id) (show IsCompact S from isCompact_Icc)
    contDiff_id (fun _ hx => hx.1)
  refine ⟨2 * M,by positivity,?_⟩
  intro J hJ hB i
  have hi : 0 ≤ J i := hJ i
  let f (z : ℝ) := tableGain u v (scale J (Pi.single i 1) z) t 1
  have hd : HasDerivAt f (slope u v J t i) 0 := Arrow.deriv_gain_zero u v hJ t i
  rw [← Real.norm_eq_abs, ← hd.deriv]
  apply norm_deriv_le_of_lip' (by positivity)
  have hj : J ∈ S := ⟨hJ,fun e => (hB e).trans (lt_add_one _).le⟩
  have hu : ∀ᶠ z in 𝓝 (0:ℝ), |z| ≤ 1 :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1))).mono
      (fun _ h => h.le)
  filter_upwards [scale_near hJ hB i,hu] with z hz hu'
  unfold f
  rw [Arrow.scale_zero,sub_zero]
  exact (hM.norm_sub_le hz hj).trans ((mul_le_mul_of_nonneg_left
    (scale_diff hJ i hu') M.coe_nonneg).trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity
end
