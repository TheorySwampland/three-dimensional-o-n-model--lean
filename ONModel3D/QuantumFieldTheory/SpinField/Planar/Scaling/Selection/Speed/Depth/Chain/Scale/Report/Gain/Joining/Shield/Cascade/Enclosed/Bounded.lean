module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Integral
import UniqueCFT.Limit.Transport
import Mathlib.Tactic.Linarith

/-! The parameter of a bounded cylinder need not stay fixed along the lattice mesh. Use joint weak convergence before evaluating its signed integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open scoped Classical Topology

variable {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}

open scoped BoundedContinuousFunction

theorem moving_bounded {E : Type} [TopologicalSpace E] (hS : IsRawField S)
    (hl : Tendsto (fun k => law ν S z (a k)) atTop (𝓝 μ))
    {u : ℕ → E} {v : E} (hu : Tendsto u atTop (𝓝 v)) {F : Field 2 → E → ℝ}
    (hf : Continuous (Function.uncurry F)) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ ω y, |F ω y| ≤ C) :
    Tendsto (fun k => ∫ σ, F (sample S z (a k) σ) (u k) ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, F ω v ∂μ.toMeasure)) := by
  let clip : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun y => min C (max (-C) y))
    (continuous_const.min (continuous_const.max continuous_id)) C fun y => by
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨le_min (neg_le_self hC) (le_max_left ..),min_le_left ..⟩
  have he (ω : Field 2) (y : E) : clip (F ω y) = F ω y := by
    change min C (max (-C) (F ω y)) = _
    obtain ⟨hl,hr⟩ := abs_le.mp (hb ω y)
    rw [max_eq_right hl,min_eq_right hr]
  have hc (y : E) : Continuous (fun ω => F ω y) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have hm := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (UniqueCFT.tendsto_map_joint (T := F) hl hu hf) clip
  have hi (P : FieldLaw 2) (y : E) :
      (∫ s, clip s ∂(P.map fun ω => F ω y).toMeasure) = ∫ ω, F ω y ∂P.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map (hc y).aemeasurable
      clip.continuous.aestronglyMeasurable]
    simp only [he]
  simp only [hi] at hm
  refine hm.congr fun k => ?_
  rw [law,ProbabilityMeasure.toMeasure_map,integral_map
    (lattice_scaled hS z (a k)).1.aemeasurable (hc _).aestronglyMeasurable]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
