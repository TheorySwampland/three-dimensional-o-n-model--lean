module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Symbol
import Mathlib.MeasureTheory.Constructions.Pi

/-! A bounded symbol may be replaced by zero outside the punctured open cube.
The new symbol is measurable and bounded everywhere, and it has the same
values wherever the old one is known to be continuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open MeasureTheory Ward

/-- The symbol on the punctured open cube and zero elsewhere. -/
def cut (F : Momentum → ℂ) : Momentum → ℂ := (interior zone \ {0}).indicator F

theorem cut_eq {F : Momentum → ℂ} {k : Momentum} (hk : k ∈ interior zone \ {0}) :
    cut F k = F k := Set.indicator_of_mem hk F

theorem cut_off {F : Momentum → ℂ} {k : Momentum} (hk : k ∉ interior zone \ {0}) :
    cut F k = 0 := Set.indicator_of_notMem hk F

theorem isOpen_punctured : IsOpen (interior zone \ {0} : Set Momentum) :=
  isOpen_interior.sdiff isClosed_singleton

theorem punctured_ae : ∀ᵐ k ∂(volume.restrict zone : Measure Momentum), k ∈ interior zone \ {0} := by
  have h : interior zone =ᵐ[volume] zone := by
    change interior (cube 3) =ᵐ[volume] _
    rw [interior_cube, volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin 3 => (volume : Measure ℝ))
      (f := fun _ => -Real.pi) (g := fun _ => Real.pi)
  rw [← Measure.restrict_congr_set h]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0 : Momentum)))]
    with k hk h₀
  exact ⟨hk, h₀⟩

theorem cut_ae (F : Momentum → ℂ) : cut F =ᵐ[volume.restrict zone] F :=
  punctured_ae.mono fun _ hk => cut_eq hk

theorem measurable_cut {F : Momentum → ℂ} (hF : ContinuousOn F (interior zone \ {0})) :
    Measurable (cut F) := by
  classical
  rw [cut, ← Set.piecewise_eq_indicator]
  exact hF.measurable_piecewise continuousOn_const isOpen_punctured.measurableSet

theorem continuousAt_cut {F : Momentum → ℂ} (hF : ContinuousOn F (interior zone \ {0}))
    {k : Momentum} (hk : k ∈ interior zone \ {0}) : ContinuousAt (cut F) k :=
  (hF.continuousAt (isOpen_punctured.mem_nhds hk)).congr
    (Filter.eventually_of_mem (isOpen_punctured.mem_nhds hk) fun _ h => (cut_eq h).symm)

theorem norm_cut_le {F : Momentum → ℂ} {C : ℝ} (hC : ∀ k ∈ zone, k ≠ 0 → ‖F k‖ ≤ C)
    (h₀ : 0 ≤ C) (k : Momentum) : ‖cut F k‖ ≤ C := by
  by_cases hk : k ∈ interior zone \ {0}
  · rw [cut_eq hk]
    exact hC k (interior_subset hk.1) hk.2
  · rw [cut_off hk, norm_zero]
    exact h₀

theorem reads_cut {K : Site → ℝ} {d : Momentum} {F : Momentum → ℂ} (hF : HasSymbol K d F) :
    Reads K fun k => phase d k * cut F k := by
  have h := reads_of_symbol hF
  have he : (fun k => phase d k * cut F k) =ᵐ[volume.restrict zone] fun k => phase d k * F k :=
    (cut_ae F).mono fun k hk => by dsimp only; rw [hk]
  refine ⟨h.integrable.congr he.symm, fun x => ?_⟩
  rw [← h.value x]
  exact integral_congr_ae (he.mono fun k hk => by dsimp only at hk ⊢; rw [hk])

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
