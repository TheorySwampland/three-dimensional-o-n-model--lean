module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Through
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Read

/-! Take the inverse of a local matrix on the complete Taylor diagonal. Only the constant term has to remain in a common analytic neighborhood. The degrees and directions are unrestricted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move PowerSeries WordJet
open Reconcile.Projection (capture coeff_jet capture_inverse jet_linear)
open scoped Classical Topology _root_.Ring Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {κ X : Type} [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}

local notation "Op" => (κ → ℝ) →L[ℝ] κ → ℝ

open scoped ENNReal

theorem sampled_inverse {o : (κ → ℝ) →L[ℝ] κ → ℝ}
    {a : FormalMultilinearSeries ℝ ((κ → ℝ) →L[ℝ] κ → ℝ) ((κ → ℝ) →L[ℝ] κ → ℝ)}
    (hu : IsUnit o) (ha : HasFPowerSeriesAt _root_.Ring.inverse a o) :
    ∀ᶠ z in 𝓝 o, ∀ (P : Family ℕ X (Op)) (s : ℕ), origin (P s) = z → ∀ x,
      matrix P s x * matrix (atTable a o P) s x = 1 ∧
      matrix (atTable a o P) s x * matrix P s x = 1 := by
  obtain ⟨r,hr⟩ := ha
  filter_upwards [Metric.eball_mem_nhds _ hr.r_pos,Units.isOpen.mem_nhds hu]
    with z hz hi P s he x
  subst z
  have h₀ : (‖origin (P s) - o‖₊ : ℝ≥0∞) < r := by
    simpa [eDist_eq_eNorm_sub] using! hz
  have h (m : ℕ) :
      Through m (matrix P s x * matrix (atTable a o P) s x) 1 ∧
      Through m (matrix (atTable a o P) s x * matrix P s x) 1 := by
    let B := (P s).partialSum (m+1)
    have hu' : IsUnit (B 0) := by
      unfold B
      rw [partialSum_zero]
      exact hi
    have hB : AnalyticAt ℝ B 0 := by
      unfold B
      exact Finset.analyticAt_fun_sum _ fun i _ =>
        ((P s) i).analyticAt.comp (f := fun z : X => fun _ : Fin i => z)
          (AnalyticAt.pi (f := fun _ : Fin i => id) fun _ => analyticAt_id)
    have h₁ := (through_series P s m x).symm
    have h₂ : Through m (matrix (atTable a o P) s x) (capture (fun y => (B y)⁻¹ʳ) x) := by
      intro n hn i j
      have ht := (Flow.entry i j).comp_hasFPowerSeriesOnBall (hr.changeOrigin h₀)
      rw [add_sub_cancel] at ht
      rw [element,capture,Matrix.of_apply,coeff_jet]
      have h' := polynomial_at (P s) ht.hasFPowerSeriesAt hn x
      rw [linear_compose] at h'
      exact h'.symm
    obtain ⟨h₃,h₄⟩ := capture_inverse hB hu' x
    exact ⟨h₃ ▸ (h₁.mul h₂),h₄ ▸ (h₂.mul h₁)⟩
  constructor
  · ext i j n
    exact (h n).1 n le_rfl i j
  · ext i j n
    exact (h n).2 n le_rfl i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track
end
