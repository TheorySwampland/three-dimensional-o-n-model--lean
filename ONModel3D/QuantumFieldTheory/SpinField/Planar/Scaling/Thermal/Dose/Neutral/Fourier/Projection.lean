module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Detection

/-! Canonical neutral lattice charge probes in the first
magnetic singlet. They are total for every centered neutral
isometry, independently of the energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Leg (Magnetic Geometry)
open Uniqueness.Rank.Radial hiding step
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d : ℝ} {m k : ℕ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : FieldLaw 2} {μ : Spectrum}

variable [FiniteDimensional ℝ E] (J : E →ₗᵢ[ℝ] Magnetic K Δ)

def Label.project (k : ℕ) (a : Label k) : E := by
  let _ := FiniteDimensional.completeSpace ℝ E
  exact J.toContinuousLinearMap.adjoint (a.read K Δ)

theorem Label.project_test (x : E) (a : Label k) :
    ⟪x,project J k a⟫_ℝ = ⟪J x,a.read K Δ⟫_ℝ := by
  let _ := FiniteDimensional.completeSpace ℝ E
  exact ContinuousLinearMap.adjoint_inner_right J.toContinuousLinearMap _ _

theorem total (hn : ∀ x, J x ∈ Leg.Insert.neutral K Δ)
    (hc : ∀ x, ⟪J x,Dipole.vacuum K Δ⟫_ℝ = 0) (x : E)
    (hx : ∀ k (a : Label k), ⟪x,Label.project J k a⟫_ℝ = 0) : x = 0 := by
  apply J.injective
  rw [map_zero]
  exact separate (hc x) (fun k a => (a.project_test J x).symm.trans (hx k a)) (hn x)

private theorem double (f : Spin.Color 2 → Magnetic K Δ) :
    (∑ i, f i) = ∑ i : Fin 2, ∑ j : Fin 2, f ![i,j] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm f,Fintype.sum_prod_type]
  rfl

theorem two {q : Fin 2 → Bool} (hq : charge q = 0) (p : Config 2 2) :
    cosine K Δ p q = ∑ i : Fin 2, state (magneticExtension K) Δ ![i,i] p := by
  rw [cosine,double]
  rw [charge,Fin.sum_univ_two] at hq
  simp only [Fin.sum_univ_two,product,Fin.prod_univ_two]
  cases h₀ : q 0 <;> cases h₁ : q 1 <;> norm_num [sign,h₀,h₁] at hq <;>
    norm_num [leg,Complex.I_mul_I]

variable {s : ℝ}

theorem flow_cosine (h : Geometry K Δ) (hs : UnitRadius s) {p : Config 2 m}
    (hp : Good p) (q : Fin m → Bool) :
    flow (magneticExtension K) Δ s (cosine K Δ p q) = s^((m:ℝ)*Δ) • cosine K Δ (s • p) q := by
  rw [cosine,cosine,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,flow_state h.conformal h.bounded hs i hp,energy_eq _ _ hs.1,smul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier
end
