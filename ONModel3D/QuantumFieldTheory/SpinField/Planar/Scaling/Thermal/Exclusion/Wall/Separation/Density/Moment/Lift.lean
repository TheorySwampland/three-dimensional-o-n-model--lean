module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Power

/-! Move the negative part of a signed moment representative to
the lattice side before applying the finite-measure moment theorem.
No exponential bound on the inserted lattice laws is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge

open Filter MeasureTheory Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {k : ℕ}
    {P : ι → FiniteMeasure (Fin k → ℝ)} {μ : FiniteMeasure (Fin k → ℝ)}
    {E : Set (Fin k → ℝ)} {ε : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {F : Ω → ℝ} {Y : Ω → (Fin k → ℝ)} {g : (Fin k → ℝ) → ℝ}

variable [IsFiniteMeasure ν]

structure Regular (ν : Measure Ω) (Y : Ω → (Fin k → ℝ)) : Prop where
  meas : Measurable Y
  pow : ∀ u (n : ℕ), MemLp (fun σ => form u (Y σ) ^ n) 2 ν
  exp : ∀ u (t : ℝ), MemLp (fun σ => Real.exp |t * form u (Y σ)|) 2 ν

def Matches (l : Filter ι) (P : ι → FiniteMeasure (Fin k → ℝ))
    (Y : Ω → (Fin k → ℝ)) (U : Lp ℝ 2 ν) : Prop :=
  ∀ u (n : ℕ), Tendsto (fun i => ∫ x, form u x ^ n ∂(P i).toMeasure)
    l (𝓝 (∫ σ, U σ * form u (Y σ) ^ n ∂ν))

theorem Matches.positive {U : Lp ℝ 2 ν} (h : Matches l P Y U)
    (hy : Regular ν Y) (hp : ∀ i u (n : ℕ), Integrable (fun x => form u x ^ n) (P i).toMeasure) :
    Moments l (fun i => P i + (minus U).law Y) ((plus U).law Y) := by
  have hn (u) (n : ℕ) :
      Integrable (fun x => form u x ^ n) ((minus U).law Y).toMeasure :=
    (minus U).integrable hy.meas ((measurable_form u).pow_const n)
      ((Lp.memLp U).neg_part.integrable_mul (hy.pow u n))
  refine ⟨fun i u n => (hp i u n).add_measure (hn u n),?_,?_⟩
  · intro u t
    refine (plus U).integrable hy.meas ?_ ((Lp.memLp U).pos_part.integrable_mul (hy.exp u t))
    exact (measurable_const.mul (measurable_form u)).abs.exp
  intro u n
  have hv := (h u n).add_const (∫ x, form u x ^ n ∂((minus U).law Y).toMeasure)
  have he := split_integral U hy.meas (g := fun x => form u x ^ n)
    ((measurable_form u).pow_const n) (hy.pow u n)
  rw [← he,sub_add_cancel] at hv
  exact hv.congr fun i => (integral_add_measure (hp i u n) (hn u n)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge
end
