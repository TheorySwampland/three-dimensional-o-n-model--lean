module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public.Entry

/-! The second moment at each fixed public design. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh

open scoped ENNReal

variable {ν : Grid.Law} {k : ℕ} {ℓ M : ℝ}

theorem entry_bound (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M)
    (i j : Fin 3) (t : Grid.Net.Public H) (v : Site) :
    MemLp (entry W ν H k ℓ M i j t v) 2 ν.toMeasure ∧
      lpNorm (entry W ν H k ℓ M i j t v) 2 ν.toMeasure ≤
        ((180*2)/4096 * Response.Root.netPrice W k 2)*M^24 := by
  have ht := Grid.Net.regular_table W H hν hk hℓ M t
  have hf := Response.Root.bounded_affine ht.center hM
    (by norm_num : (0 : ℝ) ≤ 2) (Grid.entry_bound i j)
  have hB := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left 2 (Grid.Net.variancePrice W k))
  obtain ⟨hm,hb⟩ := Response.Root.centered_lp ht (Signal.rate_pos _) hB hM
    (by norm_num : (0:ℝ) ≤ 180 * 2) hf (by decide : 1 ≤ (2 : ℕ)) (Or.inl rfl)
  simp only [Nat.cast_ofNat] at hm hb
  have hc := Grid.cost_poly (Signal.rate_pos (Grid.Net.variancePrice W k)) hB hM
    (Grid.Net.channels (k := k) (by linarith : 1 ≤ (k : ℝ)) hM) 2
  have hp := Posterior.shift_preserving hν v
  refine ⟨hm.comp_measurePreserving hp,?_⟩
  refine (congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
    (p := 2) hm.aestronglyMeasurable hp)).le.trans (hb.trans ?_)
  rw [mul_left_comm, mul_assoc ((180*2:ℝ)/4096) (Response.Root.netPrice W k 2)]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public
