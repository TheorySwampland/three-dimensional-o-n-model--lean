module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Neutral.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Detection
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Smooth a neutral point word with a single family of nonnegative
tests. The finite sum of color vectors is continuous at the marked
configuration, before any average is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory Stress.Geometry Stress
open Critical.Interaction (Kernel)
open Thermal.Dose.Neutral.Fourier
open Stress.Insertion.Radial (state state_smooth)
open Stress.Multiple.Expansion.Window
open scoped Topology ContDiff InnerProductSpace

open Metric
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (unitBumpTest isUnitBumpAt_unitBumpTest configBump configBump_support
    configBump_mass configBump_integrable configBump_nonneg)

theorem approximate {K : Kernel 2} {Δ : ℝ} (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    {k : ℕ} (a : Label k) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Fin (2*(k+1)) → RealTest, Valid g ∧ (∀ i x, 0 ≤ g i x) ∧
      ‖(∑ l, (product a.q l).re • window (magneticExtension K) Δ l g) - a.read K Δ‖ < ε := by
  have hc' : ContinuousAt (fun y => cosine K Δ y a.q) a.p := by
    unfold cosine
    exact tendsto_finsetSum _ fun l _ =>
      (state_smooth hc l a.good).continuousAt.tendsto.const_smul (product a.q l).re
  have he := Metric.tendsto_nhds.mp hc'.tendsto _ (half_pos hε)
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem a.good.eventually he)
  have hg := bump_valid hr (x := a.p) (fun y hy => (hb hy).1)
  let w := configBump a.p r hr
  have hw : Integrable w := configBump_integrable a.p r hr
  have hm : ∫ y, w y = 1 := configBump_mass a.p r hr
  let F := fun l : Spin.Color (2*(k+1)) => fun y =>
    (product a.q l).re • w y • state (magneticExtension K) Δ l y
  have hi (l) : Integrable (F l) := (integrable hc l hg).smul (product a.q l).re
  have heq (y) : ∑ l, F l y = w y • cosine K Δ y a.q := by
    rw [cosine,Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => smul_comm ..
  have ht : Integrable (fun y => w y • cosine K Δ y a.q) :=
    (integrable_finsetSum _ fun l _ => hi l).congr (.of_forall heq)
  refine ⟨_,hg,fun i => (isUnitBumpAt_unitBumpTest _ _ _).nonneg,?_⟩
  have hsum : ∑ l, (product a.q l).re •
      window (magneticExtension K) Δ l (fun i => unitBumpTest (a.p i) r hr) =
      ∫ y, w y • cosine K Δ y a.q := by
    simp_rw [← heq]
    rw [integral_finsetSum _ fun l _ => hi l]
    exact Finset.sum_congr rfl fun l _ => (integral_smul _ _).symm
  let v := a.read K Δ
  have hv : ∫ y, w y • v = v := by rw [integral_smul_const,hm,one_smul]
  change ‖_ - v‖ < ε
  rw [hsum,← hv,← integral_sub ht (hw.smul_const v)]
  have hbound (y) : ‖w y • cosine K Δ y a.q - w y • v‖ ≤ w y * (ε/2) := by
    by_cases hy : w y = 0
    · simp [hy]
    have hp : 0 ≤ w y := configBump_nonneg a.p r hr y
    have hd : dist (cosine K Δ y a.q) v < ε/2 :=
      (hb (configBump_support a.p r hr (Function.mem_support.mpr hy))).2
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg hp,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left hd.le hp
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hw.mul_const (ε/2))
    (Eventually.of_forall hbound)) ?_
  rw [integral_mul_const,hm,one_mul]
  exact half_lt_self hε


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
