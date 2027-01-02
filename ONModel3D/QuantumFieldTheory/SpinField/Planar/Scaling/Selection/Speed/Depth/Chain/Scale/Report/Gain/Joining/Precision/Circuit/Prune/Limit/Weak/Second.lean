module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Weak.Hilbert
public import Mathlib.MeasureTheory.Function.L2Space

/-! An eventual second-moment bound gives a single weak limit against all square-integrable
tests on the original measure space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem weak_pair {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    inner ℝ (hX.toLp X) (hY.toLp Y) = ∫ ω, X ω * Y ω ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hX.coeFn_toLp,hY.coeFn_toLp] with ω hx hy
  rw [hx,hy,Real.inner_apply]

theorem weak_subsequence {X : ℕ → Ω → ℝ} (h : ∀ n, MemLp (X n) 2 μ)
    (hb : ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, (∫ ω, X n ω ^ 2 ∂μ) ≤ C) :
    ∃ Z : Ω → ℝ, MemLp Z 2 μ ∧ ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ H : Ω → ℝ, MemLp H 2 μ →
      Tendsto (fun n => ∫ ω, X (f n) ω * H ω ∂μ) atTop (𝓝 (∫ ω, Z ω * H ω ∂μ)) := by
  obtain ⟨C,hC,hb⟩ := hb
  let u := fun n => (h n).toLp (X n)
  have hu : ∀ᶠ n in atTop, ‖u n‖ ≤ Real.sqrt C := by
    filter_upwards [hb] with n hn
    apply (Real.le_sqrt (norm_nonneg _) hC).mpr
    rw [← real_inner_self_eq_norm_sq,weak_pair (h n) (h n)]
    simpa only [pow_two] using hn
  obtain ⟨z,f,hf,ht⟩ := weak_hilbert hu
  refine ⟨z,Lp.memLp z,f,hf,fun H hH => ?_⟩
  have hz : inner ℝ z (hH.toLp H) = ∫ ω, z ω * H ω ∂μ := by
    simpa only [Lp.toLp_coeFn] using weak_pair (Lp.memLp z) hH
  have hp := ht (hH.toLp H)
  simp only [hz,u,weak_pair] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
