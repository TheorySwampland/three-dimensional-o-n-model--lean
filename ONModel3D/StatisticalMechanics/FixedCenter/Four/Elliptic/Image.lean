module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Test
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Orthogonality to the test images gives a distributional equation.
Constancy of its square-integrable solutions implies density of the
images in the centered space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Measure (ι → ℝ)}
  {A : ι → (ι → ℝ) → ℝ} {ρ : (ι → ℝ) → ℝ}

def Harmonic (A : ι → (ι → ℝ) → ℝ) (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∫ x, f x * divergence A ψ x) = 0

def image (μ : Measure (ι → ℝ)) (ρ : (ι → ℝ) → ℝ) (ha : ∀ i, ContDiff ℝ 1 (A i)) :
    Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {u | ∃ ψ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ⇑u =ᵐ[μ] L ρ A ψ}
  zero_mem' := by
    refine ⟨0, contDiff_const, HasCompactSupport.zero, (Lp.coeFn_zero ℝ 2 μ).trans ?_⟩
    exact ae_of_all _ fun x => by simp [L, divergence, D, fderiv_zero]
  add_mem' := by
    rintro u v ⟨φ,hφ,kφ,h1⟩ ⟨ψ,hψ,kψ,h2⟩
    refine ⟨fun x => φ x + ψ x,hφ.add hψ,kφ.add kψ,?_⟩
    filter_upwards [Lp.coeFn_add u v,h1,h2] with x hx hy hz
    rw [hx, Pi.add_apply, hy, hz, L_add ρ ha hφ hψ]
  smul_mem' := by
    rintro t u ⟨φ,hφ,kφ,h1⟩
    refine ⟨fun x => t * φ x,hφ.const_smul t,kφ.comp_left (g := fun y => t * y) (mul_zero t),?_⟩
    filter_upwards [Lp.coeFn_smul t u,h1] with x hx hy
    rw [hx, Pi.smul_apply, hy, smul_eq_mul, L_smul ρ ha hφ]

variable [IsProbabilityMeasure μ]

theorem Density.harmonic (h : Density μ ρ) (ha : ∀ i, ContDiff ℝ 1 (A i))
    {u : Lp ℝ 2 μ} (hu : u ∈ (image μ ρ ha)ᗮ) : Harmonic A u := by
  intro ψ hψ hk
  have hv : MemLp (L ρ A ψ) 2 μ :=
    (continuous_L h.continuous h.pos ha hψ).memLp_of_hasCompactSupport (compact_L ρ A hk)
  have he := (Submodule.mem_orthogonal _ _).mp hu (hv.toLp _)
    ⟨ψ,hψ,hk,hv.coeFn_toLp⟩
  rw [real_inner_comm, inner_eq (EventuallyEq.rfl (f := ⇑u)) hv.coeFn_toLp,
    h.integral_mul_L, neg_eq_zero] at he
  exact he

theorem Density.centered_mem (h : Density μ ρ) (ha : ∀ i, ContDiff ℝ 1 (A i))
    (hc : ∀ f, LocalSq f → Integrable (fun x => ρ x * f x^2) → Harmonic A f →
      ∃ c : ℝ, ∀ᵐ x, f x = c) {v : Lp ℝ 2 μ} (hv : ∫ x, v x ∂μ = 0) :
    v ∈ (image μ ρ ha).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro u hu
  obtain ⟨c,he⟩ := hc u (h.localSq (Lp.memLp u) (Lp.stronglyMeasurable u).measurable)
    (h.integrable (Lp.memLp u).integrable_sq) (h.harmonic ha hu)
  have hu' : ⇑u =ᵐ[μ] fun _ => c := by
    have hm : μ ≪ volume := by rw [h.measure]; exact withDensity_absolutelyContinuous _ _
    exact hm.ae_le he
  rw [inner_eq hu' (EventuallyEq.rfl (f := ⇑v)), integral_const_mul, hv, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end
