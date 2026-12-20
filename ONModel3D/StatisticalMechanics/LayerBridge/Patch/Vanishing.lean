module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Interior
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Magnet
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Signs

/-! Compare the local positive-boundary magnetization with the kernel
using the actual exterior amplitudes one layer inside. Its stationary
expectation vanishes, os/vector/patch.md, lines 18 and 49. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open Filter MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Sign (height)
open Replacement (Controlled plusMag continuous_plusMag positive height_abs signAt)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

def localMag (u : Spin N) (β : ℝ) (h : ℕ) (x : Site) (σ : SpinConfiguration N) : ℝ :=
  plus β (cell h x) (fun y => |height u (σ y)|) x

theorem continuous_localMag (u : Spin N) (β : ℝ) (h : ℕ) (x : Site) :
    Continuous (localMag u β h x) :=
  (continuous_plus β (cell h x) x).comp
    (continuous_pi fun y => ((Replacement.continuous_height u).comp (continuous_apply y)).abs)

theorem localMag_nonneg (u : Spin N) (hβ : 0 ≤ β) (h : ℕ) (x : Site)
    (σ : SpinConfiguration N) : 0 ≤ localMag u β h x σ :=
  plus_nonneg hβ (fun _ _ => abs_nonneg _) _

theorem localMag_le (u : Spin N) (hβ : 0 ≤ β) (h : ℕ) (x : Site)
    (σ : SpinConfiguration N) : localMag u β (h+1) x σ ≤ plusMag u β (cell h x) σ x := by
  let z (y : Site) := |height u (σ y)|
  have hb (y : Site) : |z y| ≤ 1 := by
    simpa only [z, abs_abs, height, norm_eq_of_mem_sphere, mul_one] using
      abs_real_inner_le_norm u.val (σ y).val
  refine (cell_plus hβ (z := z) (fun _ => abs_nonneg _) hb x h).trans_eq ?_
  refine Finset.sum_congr rfl fun b _ => congrArg (signAt b x * ·) ?_
  apply Amplitude.prob_eq_chance
  · intro y _
    rw [positive, height_abs, abs_abs]
  · intro y _
    exact (height_abs u (σ y)).symm

theorem tendsto_localMag (hβ : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) (u : Spin N) (x : Site) :
    Tendsto (fun h => ∫ σ, localMag u β h x σ ∂μ.toMeasure) atTop (𝓝 0) := by
  have hl := ((Controlled.of_stationary ht hg).tendsto_plusMag hβ hm u x).comp
    ((Replacement.tendsto_move x).comp Replacement.tendsto_box)
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine squeeze_zero (fun h => integral_nonneg (localMag_nonneg u hβ.le (h+1) x))
    (fun h => ?_) hl
  exact integral_mono
    ((continuous_localMag u β (h+1) x).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_plusMag u β (cell h x) x).integrable_of_hasCompactSupport (.of_compactSpace _))
    (localMag_le u hβ.le h x)

theorem integral_localMag_eq (ht : IsTranslationInvariant μ) (u : Spin N) (β : ℝ)
    (h : ℕ) (x : Site) :
    (∫ σ, localMag u β h x σ ∂μ.toMeasure) = ∫ σ, localMag u β h 0 σ ∂μ.toMeasure := by
  have hb : cell h 0 = box h := by
    ext y
    simpa only [cell, zero_add] using (mem_move (Λ := box h) 0 y)
  have he (σ : SpinConfiguration N) : localMag u β h x σ = localMag u β h 0 (shift x σ) := by
    rw [localMag, localMag, hb]
    simpa only [cell, shift, add_zero] using plus_move β (box h) (fun t => |height u (σ t)|) x 0
  simp only [he]
  rw [← integral_translate _ _ (continuous_localMag u β h 0), (translationInvariant_iff μ).mp ht x]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
end
