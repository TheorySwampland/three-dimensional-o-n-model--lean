module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Approximation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Mean
import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fourth moment bound gives one truncation height for the whole
tail. The record is local on the first exterior layer of the smaller ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Stress.Fixed
open scoped InnerProductSpace Topology BoundedContinuousFunction

open StatisticalMechanics
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement

variable {K : ℝ}

def shell (ν : Bond.State) (n : ℕ) : Bond.Observable :=
  ⟨fun σ => resample betaChi (ball ((n:ℝ)/16)) (Unit.U ν 0) σ / D ν (width 1 n),
    (continuous_resample betaChi (ball ((n:ℝ)/16)) (Unit.U ν 0)).div_const _⟩

theorem shell_local (ν : Bond.State) {n : ℕ} (hn : 64 ≤ n) :
    DependsOn (shell ν n) (inner n : Set Site) := by
  have hn' : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hsub : edge 0 ⊆ ball ((n:ℝ)/16) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact zero_mem_ball (by linarith only [hn'])
    rw [Finset.mem_singleton.mp hx,zero_add]
    exact step_mem_ball (by linarith only [hn']) _
  obtain ⟨g,hg⟩ := Stiffness.Decouple.exists_observe (edge_depends ν 0)
  have h := Stiffness.Window.dependsOn_resample betaChi hsub g
  rw [hg] at h
  intro σ τ he
  exact congrArg (· / D ν (width 1 n)) (h fun i hi =>
    he i (mem_ball.mpr (by linarith only [hn',(norm_wall
      (show i ∈ wall (ball ((n:ℝ)/16)) from hi)).2])))

private def unitClip (K : ℝ) (F : Bond.Observable) : Bond.Observable :=
  ⟨fun σ => Trim.clip K (F σ) / K,
    (continuous_const.min (continuous_const.max F.continuous)).div_const _⟩

private theorem unitClip_test (hK : 0 < K) (F : Bond.Observable) :
    Gap.Report.Test (unitClip K F) 1 := by
  refine ⟨(unitClip K F).continuous.measurable,fun σ => ?_⟩
  change |Trim.clip K (F σ) / K| ≤ 1
  rw [abs_div,abs_of_pos hK,div_le_one hK]
  exact Trim.clip_bound hK.le _

private theorem unitClip_error (hK : 0 < K) (F : Bond.Observable) (ν : Bond.State) :
    ‖vector ν F - K • vector ν (unitClip K F)‖ ^ 2 ≤
      (∫ σ, |F σ|^4 ∂ν.toMeasure) / K^2 := by
  rw [← vector_smul, vector, vector,← map_sub,← real_inner_self_eq_norm_sq,ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    smul_eq_mul]
  have hf : Integrable (fun σ => |F σ|^4) ν.toMeasure :=
    (F.continuous.abs.pow 4).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg : Integrable (fun σ => (F σ - K*unitClip K F σ)*(F σ - K*unitClip K F σ)) ν.toMeasure :=
    ((F.continuous.sub (continuous_const.mul (unitClip K F).continuous)).mul
      (F.continuous.sub (continuous_const.mul (unitClip K F).continuous))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  rw [← integral_div]
  refine integral_mono hg (hf.div_const _) fun σ => ?_
  change (F σ - K*(Trim.clip K (F σ)/K)) * (F σ - K*(Trim.clip K (F σ)/K)) ≤ _
  rw [mul_div_cancel₀ _ hK.ne',← sq,← sq_abs (F σ - Trim.clip K (F σ))]
  exact (pow_le_pow_left₀ (abs_nonneg _) (Posterior.clip_error_sq hK _) 2).trans_eq
    (by rw [div_pow,← pow_mul,← abs_pow,abs_of_nonneg (show 0 ≤ F σ ^ (2*2) by rw [pow_mul]; exact sq_nonneg _)])

theorem truncate {ν : Bond.State} {u : ℕ → ℕ} {l : Filter ℕ} {C : ℝ}
    (ht : Tendsto u l atTop)
    (hm : ∀ᶠ i in l, (∫ σ, |shell ν (u i) σ|^4 ∂ν.toMeasure) ≤ C) :
    Approximation ν u l (fun i => shell ν (u i)) := by
  intro d hd
  let K := (Real.sqrt |C| + 1)/d
  have hK : 0 < K := by unfold K; positivity
  have hC : C ≤ d^2*K^2 := by
    rw [← mul_pow,show d*K = Real.sqrt |C| + 1 by unfold K; field_simp]
    refine (le_abs_self _).trans ?_
    exact (Real.sq_sqrt (abs_nonneg C)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right zero_le_one) 2)
  refine ⟨K,hK,fun i => unitClip K (shell ν (u i)),?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 64),hm] with i hi hmi
  refine ⟨unitClip_test hK _,?_,le_of_sq_le_sq ?_ hd.le⟩
  · intro σ τ he
    exact congrArg (fun z => Trim.clip K z / K) (shell_local ν hi he)
  exact (unitClip_error hK _ ν).trans ((div_le_iff₀ (sq_pos_of_pos hK)).mpr (hmi.trans hC))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact
end
