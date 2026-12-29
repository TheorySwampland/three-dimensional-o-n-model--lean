module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.InverseLaw

/-! Marginalizing a genuinely omitted letter and identifying its initial kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (Stress.Fixed.Construction.Mesh.Root.Block.width m) A} {hk : K.push q = q}

open Meet.Reading.Orbit.Insertion

variable {ι : Type} {e : Estimates hk} {w : ℕ → Density ι e}
    {U : (ι →₀ ℕ) → Module.End ℝ (regular hk)} {i : Site}

theorem Predicts.initial_missing (h : Predicts w (puncture i) U) (f : regular hk) :
    U 0 f = eliminate e i (reverse e f) := by
  apply Subtype.ext
  refine tendsto_nhds_unique (h.approaches 0 f) ?_
  simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,Density.initial_read]
  refine (puncture_limit hk i (step hk f.val)).congr fun n => ?_
  change _ = Reverse.stage (source hk) K q (puncture i n) f.val
  rw [← Reverse.project _ hk]
  rfl

theorem Predicts.letter_initial (h : Predicts w (puncture i) U)
    (x : ↥({i} : Finset Site) → A) :
    missingLetter e i x U 0 = eliminate e i (flag {i} x ⟨_,regular_one e⟩) := by
  rw [missingLetter,likelihood,h.initial_missing,← eliminate_insert]
  have hc : reverse e ⟨_,regular_one e⟩ = ⟨_,regular_one e⟩ := Subtype.ext (Orbit.constant hk)
  rw [hc]
  rfl

variable [DecidableEq ι] [Fintype ι]

theorem Predicts.letter_total (h : Predicts w (puncture i) U) (d : ι →₀ ℕ) :
    (∑ x : ↥({i} : Finset Site) → A, missingLetter e i x U d) =
      if d = 0 then ⟨_,regular_one e⟩ else 0 := by
  have hu : ∑ x : ↥({i} : Finset Site) → A, likelihood e i x = ⟨_,regular_one e⟩ := by
    simp only [likelihood,Reference.Action.Mask.pull,LinearMap.sum_apply,LinearMap.smul_apply]
    rw [sum_comm]
    simp only [← Finset.sum_smul,show ∀ y, (∑ x, (K.block {i} y).mass x) = 1 from
      fun y => (K.block {i} y).total,one_smul]
    exact (label (hk := hk)).total _ _
  change (∑ x : ↥({i} : Finset Site) → A, U d (likelihood e i x)) = _
  rw [← map_sum,hu,h.approaches.fixed]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
