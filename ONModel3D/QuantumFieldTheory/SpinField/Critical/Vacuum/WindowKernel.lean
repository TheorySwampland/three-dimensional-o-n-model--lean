module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.TimeGlue
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.WindowEstimate
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.TimeAxis

/-! Assemble the common ordered kernel and recover the positive-time
edge from its chart trace, os/time.md (6)–(8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
open OSReconstruction OSReconstruction.OSIIChapterV Filter
open QFTInfra.OsterwalderSchraderAxiom
open scoped Topology

variable {k : ℕ} [NeZero k] {N : ℕ+} {C D : ℝ} {d : Kernel N} {l : Fin (k+1) → Fin N}

def of_windows (hC : 1 ≤ C) (hD : 1 ≤ D)
    (F : ∀ t : ℝ, 0 < t → TimeWindow k C D t) (hF : ∀ t ht, (F t ht).OnChart d l) :
    TimeKernel k 1 (windowRate C D) where
  complex := joinedTime F
  continuous := joinedTime_continuous hF
  holomorphic := joinedTime_holomorphic hF
  bound := by
    intro z hz y
    rw [joinedTime_apply hz,one_mul]
    exact ((F _ (div_pos (gap_pos hz) (by norm_num : (0 : ℝ) < 12))).bound z
      (mem_timeWindow_gap hz) y).trans (window_bound hC hD hz)

theorem of_windows_onChart (hC : 1 ≤ C) (hD : 1 ≤ D)
    (F : ∀ t : ℝ, 0 < t → TimeWindow k C D t) (hF : ∀ t ht, (F t ht).OnChart d l) :
    (of_windows hC hD F hF).OnChart d l := by
  intro τ hτ y
  have hz := (osiiPositiveRealTimeEmbed_mem_rightHalfPlane_iff τ).mpr hτ
  change joinedTime F (osiiPositiveRealTimeEmbed τ) y = _
  rw [joinedTime_apply hz]
  exact hF _ _ τ (fun j => mem_timeWindow_gap hz j) y

theorem of_windows_timeEdge {M : MomentFamily N} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (F : ∀ t : ℝ, 0 < t → TimeWindow k C D t) (hF : ∀ t ht, (F t ht).OnChart d l)
    (hd : ChartDensity M d) (ht : TranslationInvariant M) :
    TimeEdge (M (k+1) l) (of_windows hC hD F hF).stage :=
  (of_windows_onChart hC hD F hF).timeEdge hd ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
