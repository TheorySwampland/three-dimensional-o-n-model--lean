module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Choice
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! First choose an increasing family of finite observations on a
fixed row. Its square-root amplitudes converge in total absolute
error before the temperature or physical scale changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Equator.Plane (Bit data block layer block_mono)
open Equator.Plane.Bridge (Row hit area measurable_hit agree entry continuous_update_event)
open LayerBridge.Surface UniqueCFT.Entropy
open Light.Plane (shell shell_exhaust)

variable (β : Band)

private theorem restricted {D : Finset Site} {ν : ProbabilityMeasure Config}
    {E : Set Config} {F : Config → ℝ} (h : Updates β.val D ν) (he : MeasurableSet E)
    (hf : Continuous F) :
    (∫ σ in E, F σ ∂ν.toMeasure) =
      ∫ σ, ∫ τ in E, F τ ∂(updateLaw β.val D σ).toMeasure ∂ν.toMeasure := by
  simpa only [integral_indicator he] using
    h.integral ((hf.integrable_of_hasCompactSupport (.of_compactSpace _)).indicator he)

theorem event_limit {D : Finset Site} {E : Set Config} {F : Config → ℝ}
    (he : MeasurableSet[CenterPlane.observed 2 (D : Set Site)] E) (hf : Continuous F) :
    Tendsto (fun n => ∫ σ in E, F σ ∂(sample β n).toMeasure) atTop
      (𝓝 (∫ σ in E, F σ ∂(XY.freeState β).toMeasure)) := by
  let g : C(Config, ℝ) := ⟨_,continuous_update_event he hf β.val⟩
  have hν := XY.freeState_free (Length.in_band β.property).1.le
  have ht : Tendsto (sample β) atTop (𝓝 (XY.freeState β)) :=
    (isFreeBoundaryState_iff_tendsto _ _ (fun _ => XY.aligned)).mp hν
  have hi := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht (.mkOfCompact g)
  have h : Updates β.val D (XY.freeState β) :=
    (gibbs_iff_specification _ _).mp (XY.freeState_gibbs β) D
  rw [restricted β h he.1 hf]
  refine hi.congr' ?_
  filter_upwards [eventually_subset_box (neighborhood D)] with n hn
  have hu : Updates β.val D (sample β n) :=
    updates_iff.mpr (integral_resample_of_interior _ hn 0 XY.aligned)
  exact (restricted β hu he.1 hf).symm

theorem weight_limit {s : Finset Bit} (x : Row s) :
    Tendsto (fun n => UniqueCFT.Entropy.weight (data (sample β n)) x) atTop
      (𝓝 (UniqueCFT.Entropy.weight (data (XY.freeState β)) x)) := by
  have he : MeasurableSet[CenterPlane.observed 2 (area s : Set Site)] (hit x) :=
    ⟨measurable_hit x,fun _ _ h => agree h x⟩
  have hx (ν : ProbabilityMeasure Config) : UniqueCFT.Entropy.weight (data ν) x =
      ν.toMeasure.real (hit x) := by
    simpa only [Set.inter_self,UniqueCFT.Entropy.weight] using entry ν x x
  simp_rw [hx]
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using
    event_limit β he (continuous_const (y := (1:ℝ)))

def error (n m : ℕ) :=
  ∑ x : Row (shell m), |Real.sqrt (UniqueCFT.Entropy.weight (data (XY.freeState β)) x) -
    Real.sqrt (UniqueCFT.Entropy.weight (data (sample β n)) x)|

theorem error_limit (m : ℕ) : Tendsto (fun n => error β n m) atTop (𝓝 0) := by
  simpa only [sub_self,abs_zero,Finset.sum_const_zero] using!
    tendsto_finsetSum Finset.univ fun (x : Row (shell m)) _ =>
      ((weight_limit β x).sqrt.const_sub (Real.sqrt (UniqueCFT.Entropy.weight (data (XY.freeState β)) x))).abs

def accepts (p : Index) (m : ℕ) : Prop :=
  shell m ⊆ Light.Patch.total p ∧ error β p.2.1 m ≤ 1 / ((m:ℝ)+1)

open Classical in
def depth (p : Index) := Nat.findGreatest (accepts β p) p.2.1

theorem depth_spec (p : Index) : accepts β p (depth β p) := by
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

def selected (p : Index) := shell (depth β p)

theorem selected_subset (p : Index) : selected β p ⊆ Light.Patch.total p := (depth_spec β p).1

theorem depth_limit (l : Filter ℕ) : Tendsto (depth β) (mesh l) atTop := by
  classical
  refine tendsto_atTop.mpr fun m => eventually_mesh.mpr (.of_forall fun _ => ?_)
  filter_upwards [Equator.Plane.Limit.eventually_layer (layer m),eventually_ge_atTop m,
    (error_limit β m).eventually_le_const
      (show (0:ℝ) < 1 / ((m:ℝ)+1) by positivity)] with n hn hmn he
  filter_upwards [eventually_ge_atTop m] with k hk
  exact Nat.le_findGreatest hmn ⟨block_mono hk hn,he⟩

theorem selected_limit (l : Filter ℕ) : Tendsto (selected β) (mesh l) atTop :=
  shell_exhaust.comp (depth_limit β l)

theorem allowance_limit (l : Filter ℕ) :
    Tendsto (fun p => 1 / ((depth β p:ℝ)+1)) (mesh l) (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp (depth_limit β l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
