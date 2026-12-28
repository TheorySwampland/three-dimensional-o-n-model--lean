module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Replica

/-! One outcome of a randomized report. The scaled angular density
is dominated by the preparation. Given the overlapping ring, pair
its two conditional marginals. Their common denominator is computed
from the inner marginal by the true redraw. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory

variable {L B K : Set Site} {X Y U : Reading} {c : ℝ} {μ : Measure Spin}

def Subdensity (μ : Measure Spin) (c : ℝ) (U : Reading) : Prop :=
  0 < c ∧ Valid U ∧ ∀ Y : Reading, Valid Y →
    c * (∫ σ, U σ * Y σ ∂vacuum) ≤ ∫ σ, Y σ ∂μ

def supply (L B K : Set Site) (U : Reading) := average B K (predictOld L U)

theorem supply_valid (L B K : Set Site) (hu : Valid U) :
    Valid (supply L B K U) := average_valid _ _ (predictOld_valid _ hu)

theorem supply_on (hk : L ∩ B = K) (U : Reading) : DependsOn (supply L B K U) K :=
  (average_scope B K (predictOld_on L U)).mono (Set.union_subset hk.le Set.Subset.rfl)

theorem supply_pair (hk : L ∩ B = K) (hu : Valid U) (hy : Valid Y) (hd : DependsOn Y K) :
    (∫ σ, supply L B K U σ * Y σ ∂vacuum) = ∫ σ, predictOld B U σ * Y σ ∂vacuum := by
  have hl : DependsOn Y L := hd.mono (hk.ge.trans Set.inter_subset_left)
  have hb : DependsOn Y B := hd.mono (hk.ge.trans Set.inter_subset_right)
  have hv := hy.mul (predictOld_valid L hu)
  have hs : DependsOn (fun σ => Y σ * predictOld L U σ) L :=
    fun _ _ h => congrArg₂ (· * ·) (hl h) (predictOld_on L U h)
  have he := redrawn hk.le hv hs
  rw [show replaced B K = resample vacuum B K from rfl,integral_resample _ _ _ hv] at he
  simp_rw [average_factor K _ hb,mul_comm (Y _)] at he
  rw [inner_predict hu hy hb,← inner_predict hu hy hl]
  exact he

def report (L B K : Set Site) (U X : Reading) (σ : Spin) :=
  predictOld B U σ * (average B K (fun τ => predictOld L U τ * X τ) σ / supply L B K U σ)

theorem numerator_le (L B K : Set Site) (hu : Valid U) (hx : Valid X) (σ : Spin) :
    average B K (fun τ => predictOld L U τ * X τ) σ ≤ supply L B K U σ := by
  have hv := predictOld_valid L hu
  have hi (T : Reading) (ht : Valid T) :
      Integrable (fun τ => T (paste B (σ,τ))) (redraw K σ) :=
    (show Valid (fun τ => T (paste B (σ,τ))) from
      ⟨ht.1.comp ((paste_measurable B).comp (measurable_const.prodMk measurable_id)),
        fun _ => ht.2 _⟩).int _
  exact integral_mono (hi _ (hv.mul hx)) (hi _ hv)
    (fun τ => mul_le_of_le_one_right (hv.2 _).1 (hx.2 _).2)

theorem report_valid (L B K : Set Site) (hu : Valid U) (hx : Valid X) :
    Valid (report L B K U X) := by
  have hv := average_valid B K ((predictOld_valid L hu).mul hx)
  have hw := supply_valid L B K hu
  refine (predictOld_valid B hu).mul ⟨hv.1.div hw.1,fun σ => ?_⟩
  refine ⟨div_nonneg (hv.2 σ).1 (hw.2 σ).1,?_⟩
  rcases (hw.2 σ).1.eq_or_lt with he | he
  · simp only [← he,div_zero]
    exact zero_le_one
  exact (div_le_one he).mpr (numerator_le _ _ _ hu hx σ)

theorem Subdensity.marginal (h : Subdensity μ c U) (hy : Valid Y) (hd : DependsOn Y B) :
    c * (∫ σ, predictOld B U σ * Y σ ∂vacuum) ≤ ∫ σ, Y σ ∂μ := by
  rw [inner_predict h.2.1 hy hd]
  exact h.2.2 Y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
