module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Cubic.Projection

/-! # No intermediate prediction degrees above a visible cubic level -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C p : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {c : Part} {Y Z : Local c n}

open Shell.Visitor (Schedule Uniform physical)

theorem unit_ratio (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => (n j : ℝ) / n j) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with j hj
  exact (div_self (Nat.cast_pos.mpr hj : (0:ℝ) < _).ne').symm

theorem read_bounded (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hv : Visible ν z (magneticProbe K Δ B) c p)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, |Z.read ν Δ n j| ≤ A := by
  by_contra! hf
  have hh (m : ℕ) : ∃ j, m ≤ j ∧ (m:ℝ) < |Z.read ν Δ n j| := by
    obtain ⟨j,hj,h'⟩ := ((hf (m+1) (by positivity)).and_eventually
      (eventually_ge_atTop m)).exists
    exact ⟨j,h',(lt_add_one _).trans hj⟩
  choose φ hφ he using hh
  have hφ' : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hg : Tendsto (fun j => |Z.read ν Δ n (φ j)|) atTop atTop :=
    tendsto_atTop_mono (fun j => (he j).le) tendsto_natCast_atTop_atTop
  obtain ⟨ψ,hψ,a,ha⟩ := hv _ (hn.comp hφ') _ (hd.along hφ')
  have hs := single_of_magnetic hν hS h hB hb
  have h' := hn.comp (hφ'.comp hψ.tendsto_atTop)
  have hl := ha.read_limit_of_ray h' (hs.continuous c _ (rayConfig_injective c one_pos))
    (hs.ray c one_pos) (spinKernelLimit_of_conformal hν hS h 2) h.normalization
    one_pos (unit_ratio h')
  exact not_tendsto_atTop_of_tendsto_nhds hl.abs (hg.comp hψ.tendsto_atTop)

theorem collapse (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hp : 3 ≤ p) (hc : ClosedAt ν (magneticTests z) c p)
    (hv : Visible ν z (magneticProbe K Δ B) c p)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p)
    (hd' : Y.Degree 3) (hy : Y.Presents ν z (magneticProbe K Δ B) 1) :
    Z.Degree 3 := by
  obtain ⟨A,hA,ha⟩ := read_bounded hν hS h hB hb hv hn hd
  let Y' := Y.scale (Z.read ν Δ n)
  have hY' : Y'.Degree 3 := by
    obtain ⟨D,hD,hb⟩ := hd'
    refine ⟨A*D,mul_pos hA hD,fun u hu hu' => ?_⟩
    filter_upwards [ha,hb u hu hu'] with j hj he
    change prediction (Z.read ν Δ n j • Y.X j) ⌊u * n j⌋₊ ≤ _
    rw [prediction_smul,mul_assoc]
    exact mul_le_mul hj he (prediction_nonneg _ _) hA.le
  have he := projected_null hν hS h ht hB hb hp hc hv hn hd hd' hy one_pos (unit_ratio hn)
  have hZ : (Z.perturb 1 Y').Degree 3 := by
    refine ⟨1,one_pos,fun u hu _ => ?_⟩
    exact (he u hu).eventually_le_const (by positivity)
  have hr := hZ.perturb hY' (-1)
  simpa only [Local.Degree,Local.perturb,one_smul,neg_one_smul,add_neg_cancel_right] using hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
