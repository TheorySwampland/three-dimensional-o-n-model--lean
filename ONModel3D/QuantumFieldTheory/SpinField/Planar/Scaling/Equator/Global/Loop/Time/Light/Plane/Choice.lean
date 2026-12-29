module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! # A growing inner record for the comparison of vacuum vectors

First fix a finite record and pass to the thermodynamic limit. The
largest admissible inner record then exhausts the whole time-zero
plane. No comparison of the entire box laws enters this choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}

def shell (m : ℕ) := block m (layer m)

theorem shell_exhaust : Tendsto shell atTop atTop := by
  simpa only [Finset.union_empty] using! Equator.Plane.Limit.exhaust ∅

def error (ν : ProbabilityMeasure Config) (n m : ℕ) :=
  ∑ x : Row (shell m), |Real.sqrt (UniqueCFT.Entropy.weight (data ν) x) - Real.sqrt (UniqueCFT.Entropy.weight (data (sample n)) x)|

theorem error_limit (hν : IsFreeBoundaryState betaChi ν) (m : ℕ) :
    Tendsto (fun n => error ν n m) atTop (𝓝 0) := by
  have he (x : Row (shell m)) :
      Tendsto (fun n => UniqueCFT.Entropy.weight (data (sample n)) x) atTop (𝓝 (UniqueCFT.Entropy.weight (data ν) x)) := by
    simpa only [Set.inter_self,UniqueCFT.Entropy.weight] using Equator.Plane.Bridge.weight_limit hν x x
  simpa only [sub_self,abs_zero,Finset.sum_const_zero] using!
    tendsto_finsetSum Finset.univ fun x _ =>
      ((he (x : Row (shell m))).sqrt.const_sub (Real.sqrt (UniqueCFT.Entropy.weight (data ν) x))).abs

def accepts (ν : ProbabilityMeasure Config) (p : Index) (m : ℕ) : Prop :=
  shell m ⊆ Patch.total p ∧ error ν p.2.1 m ≤ 1 / ((m:ℝ)+1)

open Classical in
def depth (ν : ProbabilityMeasure Config) (p : Index) :=
  Nat.findGreatest (accepts ν p) p.2.1

theorem depth_spec (ν : ProbabilityMeasure Config) (p : Index) :
    accepts ν p (depth ν p) := by
  classical
  refine Nat.findGreatest_spec (Nat.zero_le p.2.1) ?_
  have he : shell 0 = ∅ := by simp [shell,block]
  have hzero (s : Finset Bit) (hs : s = ∅) (x : Row s)
      (μ : ProbabilityMeasure (Bit → Bool)) : UniqueCFT.Entropy.weight μ x = 1 := by
    subst s
    exact UniqueCFT.Entropy.weight_empty μ x
  refine ⟨by rw [he]; exact Finset.empty_subset _,?_⟩
  simp only [error,hzero _ he,sub_self,abs_zero,Finset.sum_const_zero]
  positivity

def selected (ν : ProbabilityMeasure Config) (p : Index) := shell (depth ν p)

theorem selected_subset (ν : ProbabilityMeasure Config) (p : Index) :
    selected ν p ⊆ Patch.total p :=
  (depth_spec ν p).1

theorem depth_limit (hν : IsFreeBoundaryState betaChi ν) (l : Filter ℕ) :
    Tendsto (depth ν) (mesh l) atTop := by
  classical
  refine tendsto_atTop.mpr fun m => eventually_mesh.mpr (.of_forall fun _ => ?_)
  filter_upwards [Equator.Plane.Limit.eventually_layer (layer m),eventually_ge_atTop m,
    (error_limit hν m).eventually_le_const
      (show (0:ℝ) < 1 / ((m:ℝ)+1) by positivity)] with n hn hmn he
  filter_upwards [eventually_ge_atTop m] with k hk
  exact Nat.le_findGreatest hmn ⟨block_mono hk hn,he⟩

theorem selected_limit (hν : IsFreeBoundaryState betaChi ν) (l : Filter ℕ) :
    Tendsto (selected ν) (mesh l) atTop :=
  shell_exhaust.comp (depth_limit hν l)

theorem allowance_limit (hν : IsFreeBoundaryState betaChi ν) (l : Filter ℕ) :
    Tendsto (fun p => 1 / ((depth ν p:ℝ)+1)) (mesh l) (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp (depth_limit hν l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
