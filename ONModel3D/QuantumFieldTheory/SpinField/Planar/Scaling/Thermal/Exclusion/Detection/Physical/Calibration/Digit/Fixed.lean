module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Algebra
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Vary
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! At fixed digit depth both the sample matrix entries and those
of the genuine whole-plane readings have a common limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Digit

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Plane (Bit block block_mono mem_block)
open Equator.Plane.Bridge (Row Config)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (atom sampleAtom restrict Whole)
open Equator.Loop.Time.Light.Edge
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {B : Finset UniqueCFT.Entropy.Sweep.Site} {s t : Finset Bit} {i d k : ℕ}

open Metric
attribute [local irreducible] restrict sampleAtom digit

include hW in
theorem sample_limit {d : ℕ} (i : ℕ)
    (A : ℕ × ℕ → Matrix (Row (block d B)) (Row (block d B)) ℂ)
    (hA : ∀ q, ‖A q‖ ≤ 1)
    {N : Matrix (Row (block d B)) (Row (block d B)) ℂ} (hn : Tendsto A W (𝓝 N))
    (z : Row s) (w : Row t) :
    Tendsto (fun q : ℕ × ℕ => ⟪sampleAtom (i,q) z,
      Coarse.act (block d B) (A q) (i,q) (sampleAtom (i,q) w)⟫_ℂ) W
      (𝓝 ⟪atom ν z,digit hν (block d B) N (atom ν w)⟫_ℂ) := by
  refine cylinder_limit hν hW i _ (K := 1)
    (fun q => (Coarse.act_bound (A q) (i,q)).trans (hA q)) z w
    (row_act_inner hν hW i A (digit hν (block d B) N) ?_ _ _)
  intro x
  have hx := (digit_strong hν _ N (pure i) x).comp (eventually_row hW i)
  have he := ((tendsto_iff_norm_sub_tendsto_zero.mp hn).mul_const ‖x‖).add hx
  rw [zero_mul,zero_add] at he
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards with q
  let R := restrict ν (i,q)
  let F := Coarse.act (block d B) (A q) (i,q)
  let G := Coarse.act (block d B) N (i,q)
  change ‖F (R x) - R (digit hν _ N x)‖ ≤ ‖A q - N‖ * ‖x‖ + ‖G (R x) - R (digit hν _ N x)‖
  refine (norm_sub_le_norm_sub_add_norm_sub _ (G (R x)) _).trans (add_le_add ?_ le_rfl)
  change ‖(F-G) (R x)‖ ≤ _
  exact ((F-G).le_opNorm _).trans (mul_le_mul (Coarse.norm_act_sub _ _ _ _)
    (Coarse.restrict_le _ x) (norm_nonneg _) (norm_nonneg _))

include hW in
theorem fixed_error (i : ℕ) (A : ℕ × ℕ → Matrix (Row (block d B)) (Row (block d B)) ℂ)
    (hA : ∀ q, ‖A q‖ ≤ 1) (z : Row s) (w : Row t) :
    Tendsto (fun q : ℕ × ℕ =>
      ⟪sampleAtom (i,q) z,Coarse.act (block d B) (A q) (i,q) (sampleAtom (i,q) w)⟫_ℂ -
      ⟪atom ν z,digit hν (block d B) (A q) (atom ν w)⟫_ℂ) W (𝓝 0) := by
  have hm : closedBall (0 : Matrix (Row (block d B)) (Row (block d B)) ℂ) 1 ∈ W.map A :=
    Ultrafilter.mem_map.mpr (Filter.univ_mem' fun q => mem_closedBall_zero_iff.mpr (hA q))
  obtain ⟨N,_,h⟩ := IsCompact.ultrafilter_le_nhds' (isCompact_closedBall _ _) (W.map A) hm
  have hn : Tendsto A W (𝓝 N) := h
  have hd : Tendsto (fun q => digit hν (block d B) (A q) (atom ν w)) W
      (𝓝 (digit hν (block d B) N (atom ν w))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hb := (tendsto_iff_norm_sub_tendsto_zero.mp hn).mul_const ‖atom ν w‖
    rw [zero_mul] at hb
    refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hb
    have he := digit_add hν (A q-N) N
    rw [sub_add_cancel] at he
    rw [he, _root_.add_apply, add_sub_cancel_right]
    exact (digit hν _ (A q - N)).le_of_opNorm_le (digit_bound ..) _
  have hl := (tendsto_const_nhds (x := atom ν z)).inner (𝕜 := ℂ) hd
  have he := (sample_limit hν hW i A hA hn z w).sub hl
  rw [sub_self] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Digit
end
