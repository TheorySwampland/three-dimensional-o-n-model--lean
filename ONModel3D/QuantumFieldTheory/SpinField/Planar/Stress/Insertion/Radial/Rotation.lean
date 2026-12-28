module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Band
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! The Hilbert action of coordinate rotations is strongly continuous,
and the formal angular derivative is skew and commutes with dilations. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

theorem turn_isometry (hc : G.IsConformal (fun _ => Δ)) (h : i ≠ j)
    (θ : ℝ) (x : Space G Δ) : ‖turn G Δ i j θ x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, turn_inner hc h]

theorem turn_dist (hc : G.IsConformal (fun _ => Δ)) (h : i ≠ j)
    (θ : ℝ) (x y : Space G Δ) : dist (turn G Δ i j θ x) (turn G Δ i j θ y) = dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,turn_isometry hc h]

theorem turn_at (hc : G.IsConformal (fun _ => Δ)) (h : i ≠ j)
    (hd : HasDerivAt (fun θ => turn G Δ i j θ x) y 0) (t : ℝ) :
    HasDerivAt (fun θ => turn G Δ i j θ x) (turn G Δ i j t y) t := by
  have he := hd.scomp_of_eq t ((hasDerivAt_id' t).sub_const t) (by simp)
  rw [one_smul] at he
  have ha := (turn G Δ i j t).hasFDerivAt.comp_hasDerivAt t he
  refine ha.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_)
  simp only [Function.comp_apply,← turn_add hc h,show t+(θ-t) = θ by ring]

theorem turn_continuous (hc : G.IsConformal (fun _ => Δ)) (h : i ≠ j) (x : Space G Δ) :
    Continuous (fun θ => turn G Δ i j θ x) := by
  refine continuous_iff_continuousAt.mpr fun θ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨p,hp⟩ := Metric.denseRange_iff.mp (dense_lift G Δ) x (ε/3) (by positivity)
  have ht := (turn_at hc h (turn_deriv_lift hc h p) θ).continuousAt.tendsto
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/3) (by positivity)] with u hu
  refine lt_of_le_of_lt (dist_triangle4 _ (turn G Δ i j u (lift G Δ p))
    (turn G Δ i j θ (lift G Δ p)) _) ?_
  rw [turn_dist hc h,turn_dist hc h,dist_comm (lift G Δ p)]
  linarith only [hp,hu]

theorem M₀_skew (hc : G.IsConformal (fun _ => Δ)) (h : i ≠ j) (p q : Raw) :
    ⟪M₀ G Δ i j p,lift G Δ q⟫_ℝ = -⟪lift G Δ p,M₀ G Δ i j q⟫_ℝ := by
  have he := (turn_deriv_lift hc h p).inner ℝ (turn_deriv_lift hc h q)
  simp only [turn_zero hc h,turn_inner hc h] at he
  have hz := he.unique (hasDerivAt_const (0:ℝ) _)
  linarith only [hz]

theorem M₀_flow (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (h : i ≠ j) (p : Raw) :
    M₀ G Δ i j (shrink Δ ht p) = flow G Δ t (M₀ G Δ i j p) := by
  have hd := (flow G Δ t).hasFDerivAt.comp_hasDerivAt 0 (turn_deriv_lift hc h p)
  refine (turn_deriv_lift hc h (shrink Δ ht p)).unique
    (hd.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_))
  dsimp only [Function.comp_apply]
  rw [lift_shrink,← flow_lift hc hb ht,turn_flow hc hb ht h]

theorem turn_raw (hc : G.IsConformal (fun _ => Δ)) (h : i ≠ j) (t : ℝ) (p : Raw) :
    ∃ q : Raw, lift G Δ q = turn G Δ i j t (lift G Δ p) := by
  induction p using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add p q hp hq =>
    obtain ⟨p',hp'⟩ := hp
    obtain ⟨q',hq'⟩ := hq
    exact ⟨p'+q',by rw [map_add,hp',hq',map_add,map_add]⟩
  | single a r =>
    refine ⟨r • raw ((a.good.plane h t).word a.label),?_⟩
    rw [raw_single, map_smul,map_smul, lift_raw,lift_raw,map_smul,
      vector_eq_state,vector_eq_state,turn_state hc h _ _ a.good]
    rfl

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
