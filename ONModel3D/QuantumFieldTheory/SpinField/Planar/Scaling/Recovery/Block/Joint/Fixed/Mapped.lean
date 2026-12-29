module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Fixed.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Coupling.Row

/-! Write the exact finite spin regression as a ratio of integrals
on the coupling. The response may vary at every lattice index. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Fixed

open MeasureTheory Filter
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {V : ℕ → Ξ → ℝ} {Y : Ξ → ℝ}

theorem in_measure (hv : ∀ n, Measurable (V n)) (hV : ∀ n x, V n x ∈ Set.Icc (0:ℝ) 1)
    (hy : Measurable Y) (hY : ∀ x, Y x ∈ Set.Icc (0:ℝ) 1)
    (hc : Tendsto (fun n => ∫ x, |V n x - Y x| ∂ρ) atTop (𝓝 0)) :
    TendstoInMeasure ρ V atTop Y := by
  have hi (n) : Integrable (V n) ρ := Integrable.of_bound (hv n).aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_of_nonneg (hV n x).1).trans_le (hV n x).2)
  have hj : Integrable Y ρ := Integrable.of_bound hy.aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_of_nonneg (hY x).1).trans_le (hY x).2)
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
  have he := hc.div_const ε
  rw [zero_div] at he
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) he
  refine (le_div_iff₀ hε).mpr ?_
  rw [mul_comm]
  simp only [Real.norm_eq_abs]
  exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((hi n).sub hj).abs ε

open Critical
open Cell (mean read)
local notation "Ω" => SpinConfiguration 2

omit [IsProbabilityMeasure ρ] in
theorem mapped {π : Ξ → Ω} {ν : ProbabilityMeasure Ω} {F : Ω → Field 2} {W : Ω → ℝ}
    (hp : Measurable π) (hl : ρ.map π = ν.toMeasure)
    (hf : Measurable F) (hw : Measurable W) (b : ℕ → Cut) (j : ℕ) (i : Cell.Row j) :
    mean ν b j F W i =
      (∫ x in {x | read b j (F (π x)) = i}, W (π x) ∂ρ) /
        ρ.real {x | read b j (F (π x)) = i} := by
  have hs := Cell.measurable_atom b j hf i
  rw [mean,← hl,setIntegral_map hs hw.aestronglyMeasurable hp.aemeasurable,
    map_measureReal_apply hp hs]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Fixed
