module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Result
import Mathlib.Tactic.FinCases

/-! The common Gaussian bound is a closed convex constraint in real
square space. It therefore persists under angular averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar

open Critical Filter MeasureTheory Real Set
open Dyson (rotated rotated_continuous primitive sweep integral_scale)
open scoped Topology

variable {Q : FieldLaw 2} {σ : ℝ} {x : Lp ℝ 2 Q.toMeasure}

theorem tame_closed (Q : FieldLaw 2) (σ : ℝ) :
    IsClosed {x : Lp ℝ 2 Q.toMeasure | Tame Q.toMeasure rate σ x} := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨i,-,hi⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  exact Tame.limit (Z := fun n => z (i n)) (fun n => hz (i n)) (Lp.aestronglyMeasurable x) hi

theorem tame_convex (Q : FieldLaw 2) (σ : ℝ) :
    Convex ℝ {x : Lp ℝ 2 Q.toMeasure | Tame Q.toMeasure rate σ x} := by
  intro x hx y hy a b ha hb he
  have h := Tame.average (P := Q.toMeasure) (σ := σ) (s := Finset.univ)
    (w := ![a,b]) (Z := ![⇑x,⇑y]) rate_pos
    (fun i _ => by fin_cases i; exact ha; exact hb)
    (by rw [Fin.sum_univ_two]; exact he)
    (fun i _ => by fin_cases i; exact hx; exact hy)
  refine h.congr ?_
  filter_upwards [Lp.coeFn_add (a • x) (b • y),Lp.coeFn_smul a x,Lp.coeFn_smul b y]
    with w hw h₁ h₂
  rw [Fin.sum_univ_two,hw,Pi.add_apply,h₁,h₂]
  rfl

variable (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)

theorem tame_sweep (hx : Tame Q.toMeasure rate σ x) :
    Tame Q.toMeasure rate (π*σ) (sweep ht x) := by
  obtain ⟨y,hy,he⟩ := integral_scale (tame_convex Q σ) (tame_closed Q σ) (rotated_continuous ht x)
    (fun t => (hx.comp (ht t)).congr (Lp.coeFn_compMeasurePreserving x (ht t)).symm) 0 π
  rw [sub_zero] at he
  change Tame Q.toMeasure rate σ y at hy
  rw [sweep,primitive,he]
  exact (hy.const_mul pi_ne_zero).congr (Lp.coeFn_smul π y).symm

theorem sweep_smul (T : ℝ) (x : Lp ℝ 2 Q.toMeasure) :
    sweep ht (T • x) = T • sweep ht x := by
  have he (s : ℝ) : rotated ht (T • x) s = T • rotated ht x s :=
    map_smul (Lp.compMeasurePreservingₗᵢ ℝ _ (ht s)) T x
  simp only [sweep,primitive,he,intervalIntegral.integral_smul]

theorem sweep_norm_sub (x y : Lp ℝ 2 Q.toMeasure) :
    ‖sweep ht x - sweep ht y‖ ≤ ‖x-y‖ * π := by
  have he (s : ℝ) : ‖rotated ht x s - rotated ht y s‖ = ‖x-y‖ := by
    let U : Lp ℝ 2 Q.toMeasure →ₗᵢ[ℝ] Lp ℝ 2 Q.toMeasure := Lp.compMeasurePreservingₗᵢ ℝ _ (ht s)
    change ‖U x - U y‖ = _
    rw [← map_sub,U.norm_map]
  rw [sweep,sweep,primitive,primitive,← intervalIntegral.integral_sub
    ((rotated_continuous ht x).intervalIntegrable _ _) ((rotated_continuous ht y).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => (he s).le)).trans_eq ?_
  rw [sub_zero,abs_of_pos pi_pos]

theorem sweep_continuous : Continuous (sweep ht) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun y => sweep_norm_sub ht y x) ?_)
  simpa only [id_eq,sub_self,norm_zero,zero_mul] using
    (((tendsto_id (α := Lp ℝ 2 Q.toMeasure) (x := 𝓝 x)).sub (tendsto_const_nhds (x := x))).norm.mul_const π)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar
