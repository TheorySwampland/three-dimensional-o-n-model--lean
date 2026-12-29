module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Profile
import Mathlib.Tactic.Positivity


/-! Reference and approximation estimates after integrating against the spectral weight. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff
open Spectral MeasureTheory

variable {b q ε : ℝ}

noncomputable def reference (q b : ℝ) (j : ℕ) (s : ℝ) :=
  Real.exp (q*s/2) • spectral q (model b j) s

private theorem order (q : ℝ) : ∃ k : ℕ, q < 2*(k:ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (q/2)
  exact ⟨k, (div_lt_iff₀' (by norm_num)).mp hk⟩

private theorem continuous_model (b : ℝ) (j : ℕ) : Continuous (model b j) :=
  continuous_iff_continuousAt.mpr fun s => (model_deriv b j s).continuousAt

theorem reference_bound (hq : 0 < q) (hb : 0 < b) :
    ∃ C > (0:ℝ), ∀ j : ℕ, j ≤ 2 → ∀ s : ℝ, ‖reference q b j s‖ ≤ C := by
  obtain ⟨k,hk⟩ := order q
  obtain ⟨C,hC,h⟩ := model_bound hb k
  refine ⟨C * ‖(tail_mem hq hk).toLp _‖ + 1,by positivity,fun j hj s => ?_⟩
  exact (log_bound hq hk _ (continuous_model b j) (h j hj) s).trans (le_add_of_nonneg_right zero_le_one)

theorem reference_deriv (hq : 0 < q) (hb : 0 < b) {j : ℕ} (hj : j ≤ 1) (s : ℝ) :
    HasDerivAt (reference q b j)
      ((q/2) • reference q b j s + reference q b (j+1) s) s := by
  obtain ⟨k,hk⟩ := order q
  obtain ⟨C,hC,h⟩ := model_bound hb k
  have hd := profile_deriv hq hk (fun _ => model b j) (fun _ _ => 0)
    (fun _ => model b (j+1)) zero_lt_one hC (u := s)
    (A := fun _ => (0:ℝ)) (S := fun t => t) ?_ contDiff_const contDiff_id
    (by rw [abs_zero]; exact zero_lt_one)
  · unfold reference
    simpa only [profile,deriv_id'',deriv_const',zero_smul,one_smul,zero_add,mul_one] using hd
  intro a ha t
  refine ⟨(continuous_model b j).continuousAt.comp continuousAt_snd,continuousAt_const,
    (continuous_model b (j+1)).continuousAt.comp continuousAt_snd,h j (by omega) t,
    ?_,h (j+1) (by omega) t,?_⟩
  · rw [norm_zero]
    positivity
  intro A S α σ r _ hs _ hS
  subst t
  simpa only [smul_zero,zero_add,Function.comp_def] using (model_deriv b j (S r)).scomp r hS

theorem compare (hq : 0 < q) (hb : 0 < b) (he : 0 < ε) :
    ∃ g : ℝ → ℝ, (∀ x, g (-x) = g x) ∧ ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ j : ℕ, j ≤ 2 → ∀ s : ℝ, ‖profile q (jet q g 0 j) 0 s - reference q b j s‖ ≤ ε := by
  obtain ⟨k,hk⟩ := order q
  let H := ‖(tail_mem hq hk).toLp _‖
  let e := ε / (H + 1)
  have hp : 0 < e := by unfold e H; positivity
  obtain ⟨g,h₁,hg,hc,he'⟩ := approximation q hb k hp
  obtain ⟨C,hC,hb'⟩ := model_bound hb k
  obtain ⟨δ,hd,B,hB,hu⟩ := jets q hg hc k
  refine ⟨g,h₁,hg,hc,fun j hj s => ?_⟩
  have hz : |(0:ℝ)| < δ := by rw [abs_zero]; exact hd
  have hf (y : ℝ) := hu 0 j (by omega) 0 hz y
  have hm : Continuous (jet q g 0 j 0) := continuous_iff_continuousAt.mpr fun y =>
    (hf y).1.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  let D := fun y => jet q g 0 j 0 y - model b j y
  have hD : Continuous D := hm.sub (continuous_model ..)
  have hr : spectral q (jet q g 0 j 0) s - spectral q (model b j) s = spectral q D s := by
    refine Lp.ext ?_
    have hh := (log_apply hq hk _ hm (fun y => (hf y).2.1) s).sub
      (log_apply hq hk _ (continuous_model b j) (hb' j hj) s)
    exact (Lp.coeFn_sub ..).trans (hh.trans (log_apply hq hk D hD (he' j hj) s).symm)
  rw [profile,reference,← smul_sub,hr]
  refine (log_bound hq hk D hD (he' j hj) s).trans ?_
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hp.le).trans_eq
    (div_mul_cancel₀ ε (by unfold H; positivity : H+1 ≠ 0))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
