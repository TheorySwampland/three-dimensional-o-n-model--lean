module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Chart.Riesz

/-! A moment bound on finite sums, with no coefficients depending
on the lattice, supplies a single signed representative on the
chosen observations. -/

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

open scoped InnerProductSpace

abbrev Index (k : ℕ) := (Fin k → ℝ) × ℕ

def value (Y : Ω → (Fin k → ℝ)) (s : Index k) (σ : Ω) :=
  form s.1 (Y σ) ^ s.2

def Gram (ν : Measure Ω) (Y : Ω → (Fin k → ℝ)) (m : Index k → ℝ) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ) (b : Fin n → Index k),
    (∑ i, a i * m (b i))^2 ≤ C * ∫ σ, (∑ i, a i * value Y (b i) σ)^2 ∂ν

namespace Regular

variable (h : Regular ν Y)

def vector (s : Index k) := (h.pow s.1 s.2).toLp (value Y s)

theorem combination {n : ℕ} (a : Fin n → ℝ) (b : Fin n → Index k) :
    ‖∑ i, a i • h.vector (b i)‖^2 = ∫ σ, (∑ i, a i * value Y (b i) σ)^2 ∂ν := by
  have hs (i) : (fun σ => (a i • h.vector (b i)) σ) =ᵐ[ν]
      fun σ => a i * value Y (b i) σ := by
    refine (Lp.coeFn_smul _ _).trans ?_
    exact ((h.pow (b i).1 (b i).2).coeFn_toLp).mono fun σ hσ => congrArg (a i * ·) hσ
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => a i • h.vector (b i)),
    ae_all_iff.mpr hs] with σ hσ he
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,hσ]
  exact congrArg (· ^ 2) (Finset.sum_congr rfl fun i _ => he i)

include h in
theorem represent {C : ℝ} (hc : 0 ≤ C)
    {m : Index k → ℝ} (hb : Gram ν Y m C)
    (hm : ∀ s : Index k, Tendsto (fun i => ∫ x, form s.1 x ^ s.2 ∂(P i).toMeasure)
      l (𝓝 (m s))) :
    ∃ U : Lp ℝ 2 ν, ‖U‖^2 ≤ C ∧ Matches l P Y U := by
  obtain ⟨U,hu,he⟩ := Chart.riesz h.vector m hc (fun n a b => by
    rw [h.combination]
    exact hb n a b)
  refine ⟨U,hu,fun u n => ?_⟩
  have hx : m (u,n) = ∫ σ, U σ * form u (Y σ) ^ n ∂ν :=
    (he (u,n)).symm.trans (inner_value U (h.pow u n))
  rw [← hx]
  exact hm (u,n)

end Regular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge
end
