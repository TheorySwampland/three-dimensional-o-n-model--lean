module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Heat.Covariance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Concentrate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Slab
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Geometry
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVApproxIdentityConvolution

/-! Independent space and time cutoffs provide centered Schwartz kernels and their translates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Filter MeasureTheory Metric QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Rotation (Plane)
open Margin (slabTest slabTime spatialWindow)
open OSReconstruction.OSIIChapterV (SchwartzTimeApproximateIdentity)
open SCV (translateSchwartz translateSchwartz_apply)
open scoped Topology

def independentSlab (n k : ℕ) (a : ℝ) (y : Plane) : RealTest :=
  Probe.placed (slabTest n (Transfer.chartSmooth k y) (Transfer.chartCompact k y)) a

def mixedKernel (n k : ℕ) : RealTest :=
  slabTest n (Transfer.chartSmooth k 0) (Transfer.chartCompact k 0)

private theorem mixedKernel_apply (n k : ℕ) (x : Point 2) :
    mixedKernel n k x = slabTime n (x 0) * spatialWindow k (Transfer.swap (Reading.event x).2) := by
  rw [mixedKernel, Margin.slabTest, Reading.test_apply, Margin.slab]
  change _ * spatialWindow k (Transfer.swap (Reading.event x).2 - 0) = _
  rw [sub_zero]
  rfl

theorem mixedKernel_translate (n k : ℕ) (x : Point 2) :
    translateSchwartz (-x) (JointField.complexify (mixedKernel n k)) =
      JointField.complexify (independentSlab n k (x 0) (Transfer.swap (Reading.event x).2)) := by
  apply SchwartzMap.ext
  intro z
  rw [translateSchwartz_apply]
  change (mixedKernel n k (z + -x) : ℂ) =
    (independentSlab n k (x 0) (Transfer.swap (Reading.event x).2) z : ℂ)
  have hp := Margin.PlaneWord.placed_slab_apply
    (Transfer.chartSmooth k (Transfer.swap (Reading.event x).2))
    (Transfer.chartCompact k (Transfer.swap (Reading.event x).2)) n (z 0) (x 0)
    (Reading.event z).2
  rw [show (z 0,(Reading.event z).2) = Reading.event z from rfl,Reading.event.symm_apply_apply] at hp
  change independentSlab n k (x 0) (Transfer.swap (Reading.event x).2) z =
    slabTime n (z 0-x 0) *
      spatialWindow k (Transfer.swap (Reading.event z).2 - Transfer.swap (Reading.event x).2) at hp
  rw [hp, ← sub_eq_add_neg, mixedKernel_apply]
  rw [Reading.event.map_sub, Prod.snd_sub, map_sub Transfer.swap]
  rfl

private theorem mixedKernel_compact (n k : ℕ) : HasCompactSupport ⇑(mixedKernel n k) :=
  Margin.slabTest_compact n (Transfer.chartSmooth k 0) (Transfer.chartCompact k 0)

private theorem mixedKernel_integral (n k : ℕ) : (∫ x, mixedKernel n k x) = 1 := by
  let F (v : ℝ × Plane) := slabTime n v.1 * spatialWindow k (Transfer.swap v.2)
  calc
    _ = ∫ x : Point 2, F (Reading.event x) :=
      integral_congr_ae (.of_forall fun x => mixedKernel_apply n k x)
    _ = ∫ v, F v := Reading.event_preserving.integral_comp
      Reading.event.toHomeomorph.toMeasurableEquiv.measurableEmbedding F
    _ = _ := by
      have hp : (∫ y : Plane, spatialWindow k (Transfer.swap y)) = 1 :=
        (Transfer.swap_preserving.integral_comp
          Transfer.swap.toHomeomorph.toMeasurableEquiv.measurableEmbedding
          (spatialWindow k)).trans (Margin.spatialWindow_mass k)
      change (∫ v : ℝ × Plane, slabTime n v.1 * spatialWindow k (Transfer.swap v.2)) = 1
      rw [Measure.volume_eq_prod, integral_prod_mul (slabTime n) (fun y => spatialWindow k (Transfer.swap y)),
        Margin.slabTime_mass, hp, one_mul]

private theorem mixedKernel_support {n k : ℕ} (hkn : k ≤ n) :
    Function.support ⇑(mixedKernel n k) ⊆ ball 0 (1 / ((k : ℝ) + 1)) := by
  intro x hx
  change mixedKernel n k x ≠ 0 at hx
  rw [mixedKernel_apply] at hx
  have ht : x 0 ∈ Function.support ((Margin.timeBump n).normed volume) := left_ne_zero_of_mul hx
  have hp : Transfer.swap (Reading.event x).2 ∈
      Function.support ((Margin.spatialBump k).normed volume) := right_ne_zero_of_mul hx
  rw [(Margin.timeBump n).support_normed_eq, mem_ball_zero_iff] at ht
  rw [(Margin.spatialBump k).support_normed_eq, mem_ball_zero_iff, Transfer.swap.norm_map] at hp
  rw [mem_ball_zero_iff, pi_norm_lt_iff (by positivity : 0 < (1 / ((k : ℝ) + 1)))]
  intro i
  refine Fin.cases (ht.trans_le ?_) (fun j => ?_) i
  · change 1 / ((n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hkn)
  · exact (PiLp.norm_apply_le (Reading.event x).2 j).trans_lt hp

theorem compact_complexify (f : RealTest) (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(JointField.complexify f) := by
  refine HasCompactSupport.of_support_subset_isCompact hf ?_
  intro x hx
  exact subset_tsupport _ fun hz => hx (show (f x : ℂ) = 0 by rw [hz,Complex.ofReal_zero])

/-- Keeping the time cutoff at least as fine as the space cutoff yields an approximate identity. -/
def mixedIdentity (N : ℕ → ℕ) (hN : ∀ k, k ≤ N k) : SchwartzTimeApproximateIdentity 3 where
  test k := JointField.complexify (mixedKernel (N k) k)
  radius k := 1 / ((k : ℝ) + 1)
  nonnegative k x := by
    change 0 ≤ (↑(mixedKernel (N k) k x) : ℂ).re
    rw [Complex.ofReal_re, mixedKernel_apply]
    exact mul_nonneg (Margin.slabTime_nonneg _ _) (Margin.spatialWindow_nonneg _ _)
  real k x := Complex.ofReal_im _
  integral_one k := by
    change (∫ x : Point 2, (mixedKernel (N k) k x : ℂ)) = 1
    rw [integral_complex_ofReal,mixedKernel_integral,Complex.ofReal_one]
  compact k := by exact compact_complexify _ (mixedKernel_compact _ _)
  support k := by
    intro x hx
    exact mixedKernel_support (hN k)
      (fun hz => hx (show (mixedKernel (N k) k x : ℂ) = 0 by rw [hz,Complex.ofReal_zero]))
  radius_tendsto := tendsto_one_div_add_atTop_nhds_zero_nat

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
end
