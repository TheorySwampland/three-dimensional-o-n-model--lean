module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Gram

/-! A one-sided quadratic estimate already supplies all limiting
moments on an ultrafilter. The bound may be checked separately for
each fixed list of powers, with a common constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge

open Filter MeasureTheory Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {k : ℕ}
    {P : ι → FiniteMeasure (Fin k → ℝ)} {μ : FiniteMeasure (Fin k → ℝ)}
    {E : Set (Fin k → ℝ)} {ε : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {F : Ω → ℝ} {Y : Ω → (Fin k → ℝ)} {g : (Fin k → ℝ) → ℝ}

variable {U : Ultrafilter ι} {C : ℝ} {A : ι → Index k → ℝ}

def Estimates (l : Filter ι) (A : ι → Index k → ℝ) (ν : Measure Ω)
    (Y : Ω → (Fin k → ℝ)) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ) (b : Fin n → Index k), ∀ η > (0:ℝ), ∀ᶠ i in l,
    (∑ j, a j * A i (b j))^2 ≤
      C * (∫ σ, (∑ j, a j * value Y (b j) σ)^2 ∂ν) + η

theorem Estimates.coordinate (h : Estimates U A ν Y C) (b : Index k) :
    ∃ m : ℝ, Tendsto (fun i => A i b) (U : Filter ι) (𝓝 m) := by
  let M := C * (∫ σ, (value Y b σ)^2 ∂ν) + 1
  have h₁ : ∀ᶠ i in (U : Filter ι), (A i b)^2 ≤ M := by
    simpa only [Fin.sum_univ_one,one_mul,M] using h 1 (fun _ => 1) (fun _ => b) 1 one_pos
  have h₂ : Icc (-Real.sqrt M) (Real.sqrt M) ∈ U.map (fun i => A i b) := by
    change ∀ᶠ i in (U : Filter ι), A i b ∈ Icc _ _
    filter_upwards [h₁] with i hi
    exact abs_le.mp (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hi))
  obtain ⟨m,_,hm⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h₂
  exact ⟨m,hm⟩

theorem Estimates.limits (h : Estimates U A ν Y C) :
    ∃ m : Index k → ℝ, Gram ν Y m C ∧
      ∀ b, Tendsto (fun i => A i b) (U : Filter ι) (𝓝 (m b)) := by
  choose m hm using h.coordinate
  refine ⟨m,?_,hm⟩
  intro n a b
  have ht : Tendsto (fun i => (∑ j, a j * A i (b j))^2) (U : Filter ι)
      (𝓝 ((∑ j, a j * m (b j))^2)) :=
    (tendsto_finsetSum _ fun j _ => (hm (b j)).const_mul (a j)).pow 2
  exact le_of_forall_pos_le_add fun ε he => le_of_tendsto ht (h n a b ε he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge
end
