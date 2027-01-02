module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ancestor.Integer

/-! At every active radius, choose the last ancestor whose lower radius is still affordable. Its scale determines a uniformly bounded interval of radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch

open Filter MeasureTheory Set Metric
open scoped Classical
variable {ι σ : Type} [Fintype ι] [Fintype σ]
    {p : ι → Space} {a : ι → ℝ} {q : σ → Space} {s : σ → ℝ}
    {c C R D r : ℝ} {z : Space}
set_option maxHeartbeats 900000

open Shield.Lattice (size size_pos size_later)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
variable {m ℓ N i h : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}

theorem band (h₀ : i ≤ h) (hw : c*(width m:ℝ) ≤ C)
    (hi : c * size m ℓ N i ≤ r) (hr : r ≤ C * size m ℓ N h) :
    ∃ j ∈ Finset.Icc i h, c * size m ℓ N j ≤ r ∧ r ≤ C * size m ℓ N j := by
  let V := (Finset.Icc i h).filter fun j => c*size m ℓ N j ≤ r
  have hV : V.Nonempty :=
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,h₀⟩,hi⟩⟩
  let j := V.max' hV
  obtain ⟨hj,hs⟩ := Finset.mem_filter.mp (V.max'_mem hV)
  refine ⟨j,hj,hs,?_⟩
  rcases (Finset.mem_Icc.mp hj).2.eq_or_lt with he|he
  · rwa [show j = h from he]
  have hn : r < c * size m ℓ N (j+1) := by
    by_contra! hh
    have hx : j+1 ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.le_succ_of_le (Finset.mem_Icc.mp hj).1,he⟩,hh⟩
    exact (Nat.not_succ_le_self j) (Finset.le_max' _ _ hx)
  rw [size_later,pow_one,mul_comm (size m ℓ N j),← mul_assoc] at hn
  exact hn.le.trans (mul_le_mul_of_nonneg_right hw (size_pos ..).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
