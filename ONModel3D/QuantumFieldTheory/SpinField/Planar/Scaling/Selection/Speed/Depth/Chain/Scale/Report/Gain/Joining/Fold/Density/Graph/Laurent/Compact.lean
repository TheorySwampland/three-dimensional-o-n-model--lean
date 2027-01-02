module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Laurent.Scale
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences

/-! The finite-dimensional source is compact on every fixed time slice. The lower exponential weight controls all slices independently of the sequence index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Laurent

open Filter
open Exterior (Rated weight weight_pos)
open scoped Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {σ : ι → ℤ} {A : ι → E →L[ℝ] V}
    {γ ρ R B C : ℝ} {Y : ℤ → E} {Z : ℤ → V}

omit [NormedSpace ℝ E] in
theorem atTime (hr : 0 < ρ) (hg : ρ ≤ γ) (hy : Rated γ Y B) (n : ℤ) :
    ‖Y n‖ ≤ (weight ρ n)⁻¹ * B := by
  rw [le_inv_mul_iff₀ (weight_pos hr n)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hg n.natAbs)
    (norm_nonneg _)).trans (hy n)

variable {u : ℕ → ℤ → E} {r : ℕ → ℝ}

theorem subsequence [FiniteDimensional ℝ E] (hr : 0 < ρ)
    (h : ∀ j, ρ ≤ r j) (hu : ∀ j, Rated (r j) (u j) 1) :
    ∃ (φ : ℕ → ℕ) (Y : ℤ → E), StrictMono φ ∧
      ∀ n, Tendsto (fun j => u (φ j) n) atTop (𝓝 (Y n)) := by
  let := FiniteDimensional.proper ℝ E
  let s := fun n => Metric.closedBall (0:E) (weight ρ n)⁻¹
  have hc : IsCompact (Set.univ.pi s) := isCompact_univ_pi fun n =>
    isCompact_closedBall (0:E) (weight ρ n)⁻¹
  have hm (j : ℕ) : u j ∈ Set.univ.pi s := by
    intro n _
    unfold s
    rw [Metric.mem_closedBall,dist_zero_right]
    simpa only [mul_one] using atTime hr (h j) (hu j) n
  obtain ⟨y,_,φ,hφ,ht⟩ := hc.tendsto_subseq hm
  exact ⟨φ,y,hφ,tendsto_pi_nhds.mp ht⟩

omit [NormedSpace ℝ E] in
theorem unit_bound (hr : Tendsto r atTop (𝓝 1))
    (hu : ∀ j, Rated (r j) (u j) 1)
    (ht : ∀ n, Tendsto (fun j => u j n) atTop (𝓝 (Y n))) (n : ℤ) : ‖Y n‖ ≤ 1 := by
  have he := le_of_tendsto ((hr.pow n.natAbs).mul (ht n).norm)
    (show ∀ᶠ j in atTop, weight (r j) n * ‖u j n‖ ≤ 1 from
      .of_forall fun j => hu j n)
  simpa only [one_pow,one_mul] using he

omit [NormedSpace ℝ E] in
theorem residual {e : ℕ → ℝ} (hr : 0 < ρ) (hg : ∀ j, ρ ≤ r j)
    (he : Tendsto e atTop (𝓝 0)) (hu : ∀ j, Rated (r j) (u j) (e j)) (n : ℤ) :
    Tendsto (fun j => u j n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h₀ := he.const_mul (weight ρ n)⁻¹
  rw [mul_zero] at h₀
  exact squeeze_zero (fun _ => norm_nonneg _) (fun j => atTime hr (hg j) (hu j) n) h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Laurent
end
