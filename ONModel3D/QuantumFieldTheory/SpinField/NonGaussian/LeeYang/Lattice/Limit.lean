module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Lattice.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization

/-! The two remaining limits in os/gaussian.md after (1). At fixed mesh
remove the spatial cutoff in the specified free state, then pass to the
given scaling sequence by convergence of its mixed moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang

open Critical Filter MeasureTheory StatisticalMechanics.LeeYang
open StatisticalMechanics.PhaseDiagram (spinTwoPoint)
open scoped Topology

/-- The box normalization always uses the infinite-volume two-point
function, even before the spatial cutoff is removed. -/
theorem lattice_of_admits {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {F : Spacing → SpinConfiguration N → Field N} {hg : ∀ x, 0 ≤ spinTwoPoint ν x}
    (i : Fin N) (P : (ℕ → ℝ) → Prop) (hclosed : IsClosed {m | P m})
    (hfinite : ∀ {I : Type} [Fintype I] [Nonempty I] {H : (I → Spin N) → ℝ},
      Admits i H → ∀ {c : I → ℝ}, (∀ x, 0 ≤ c x) →
        P (fun n => mean H (fun σ => projection c i σ ^ n)))
    (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (hF : IsLatticeField (varianceUnit ν hg) F)
    (b : Spacing) {f : RealTest} (hf : ∀ x, 0 ≤ f x) :
    P (fun n => ∫ ω, (ω (componentTest i f)) ^ n ∂(ν.map (F b)).toMeasure) := by
  simp only [hF.power_integral]
  refine hclosed.mem_of_tendsto (b := atTop)
    (f := fun S n => ∫ σ, cutoff ν b i f S σ ^ n ∂ν.toMeasure)
    (tendsto_pi_nhds.mpr fun n => tendsto_integral_cutoff hF b i f
      (g := fun x => x ^ n) (continuous_id.pow n)) ?_
  filter_upwards with S
  simp only [cutoff_eq_sum]
  exact free_of_admits i P hclosed hfinite hβ hν S
    (fun _ _ => mul_nonneg (amplitude_pos hg (meshRadius_pos b)).le (hf _))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2} {a : ℕ → Spacing} {μ : FieldLaw 2}

/-- Transfer a closed single-component moment condition to any one
prescribed limit at the free susceptibility threshold. No extraction
or identification with the onset of spontaneous magnetization is used. -/
theorem limit_of_admits (P : (ℕ → ℝ) → Prop) (hclosed : IsClosed {m | P m})
    (hfinite : ∀ {I : Type} [Fintype I] [Nonempty I] {H : (I → Spin 2) → ℝ},
      Admits (N := 2) 0 H → ∀ {c : I → ℝ}, (∀ x, 0 ≤ c x) →
        P (fun n => mean H (fun σ => projection (N := 2) c 0 σ ^ n)))
    (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F) (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    {f : RealTest} (hf : ∀ x, 0 ≤ f x) :
    P (fun n => ∫ ω, (ω (componentTest (N := 2) 0 f)) ^ n ∂μ.toMeasure) := by
  let g := componentTest (N := 2) 0 f
  refine hclosed.mem_of_tendsto (b := atTop)
    (f := fun j n => ∫ ω, (ω g) ^ n ∂(ν.map (F (a j))).toMeasure)
    (tendsto_pi_nhds.mpr fun n => ?_) ?_
  · simpa only [mixedMoment, Fin.prod_const, g] using (hl.2 n (fun _ => g)).2.2
  filter_upwards [Tendsto.eventually_le_const zero_lt_one ha] with j hj
  have h := Mesh.input_of_free hν
  rw [Mesh.normalized_eq hF h.normalized hj]
  exact lattice_of_admits 0 P hclosed hfinite Threshold.betaChi_pos.le hν h.lattice (a j) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang
end
