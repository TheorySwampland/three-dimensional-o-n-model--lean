module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction

/-! The original competing sequence and every reconstruction of its law
use the same positive multiplier. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.WightmanAxiom
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ : FieldLaw 2}

/-- Convergence of the multiplier transfers all mixed moments without
discarding even the coarse indices in the integrability statement. -/
theorem competing_moments (hS : IsRawField S) (hb : ∀ᶠ a in atBot, 0 < probeNorm ν S p a)
    (hl : HasFieldLimit atBot (law ν S (probeUnit ν S p)) μ)
    {w : Spacing → Spacing} {a : ℕ → Spacing} {c : Spacing} (ha : Vanishing a)
    (hr : Tendsto (fun j => (w (a j)).val * probeNorm ν S p (a j)) atTop (𝓝 c.val)) :
    HasFieldLimit atTop (fun j => law ν S w (a j)) (μ.map (fun ω => c.val • ω)) := by
  have ht := Ratio.tendsto_atBot_of_vanishing ha
  let u := probeUnit ν S p
  have hw : HasFieldLimit atTop (fun j => law ν S u (a j)) μ :=
    ⟨hl.1.comp ht, fun n f => ⟨(hl.2 n f).1, fun j => (hl.2 n f).2.1 (a j),
      (hl.2 n f).2.2.comp ht⟩⟩
  have hq : Tendsto (fun j => (w (a j)).val / (u (a j)).val) atTop (𝓝 c.val) := by
    refine hr.congr' ?_
    filter_upwards [ht.eventually hb] with j hj
    simp only [u, probeUnit, dite_eq_left hj, div_inv_eq_mul]
  have he : (fun j => law ν S w (a j)) = (fun j => (law ν S u (a j)).map
      (fun ω => ((w (a j)).val / (u (a j)).val) • ω)) :=
    funext fun j => law_change ν hS u w (a j)
  rw [he]
  exact fieldLimit_map_smul hw hq

theorem classify {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    (hS : IsRawField S) (hb : ∀ᶠ a in atBot, 0 < probeNorm ν S p a)
    (hl : HasFieldLimit atBot (law ν S (probeUnit ν S p)) μ)
    (hv : (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂μ.toMeasure) = 1)
    (hW : Reconstructs μ M W) : ClassifiesUnits ν S p μ W := by
  intro w a η ha hw hn
  obtain ⟨c, hr, hc⟩ := ratio_on_mesh hS hb ha hw hn
    (hl.1.comp (Ratio.tendsto_atBot_of_vanishing ha)) hv
  refine ⟨c, hr, hc, ?_⟩
  rw [(hc c).mpr rfl]
  have hrec := reconstructs_smul hW c
  refine ⟨competing_moments hS hb hl ha hr, ⟨_, _, hrec⟩, fun T V hV => ?_⟩
  rw [reconstructs_unique hV hrec]
  exact fun _ _ _ => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
