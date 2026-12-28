module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Velocity

/-! Common rates for all separated observations. The contact core,
local comparison exponents and inverse powers in the discretization
can be chosen for each nonempty word separately. No local estimate
is used for an odd label multiplicity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate

open Critical NonGaussian MeasureTheory Filter Set Stress.Fixed
open Speed (spacing exponential)
open Discrete (Raw signal price changeError testError)
open Contact (Probe width)
open Equator.Orbit (timeAct)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {U : ℝ → Raw} {t₀ α d β ξ η K μ R : ℝ}

theorem bounds_of_mesh (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hμ : 0 < μ) (hR : 1 ≤ R)
    (hcharge : ∀ᶠ j : ℕ in atTop, Charge.Regular (Charge.mass ν) μ R (2 ^ j))
    (hη : 0 ≤ η) (hα : 0 < α) (hd : 0 < d)
    (hξ : 0 < ξ) (hδ : ξ < 1 / 200 * (α / 20) * d) (hδ₁ : 1 / 200 * (α / 20) * d < 1)
    (hβξ : β < ξ) (hK : ∀ t ≥ t₀, signal U t ≤ K)
    (hv : ∀ s ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => U s σ i j))
    (hU : ∀ᶠ t in atTop, ∃ r D, Construction.Mesh.Local ν (U t) r D)
    (h : ∀ i : Separate.Test, 0 < i.n → (∀ k, Even (Finset.univ.filter fun j => i.l j = k).card) →
      ∃ σ κ τ L C ε A B γ : ℝ, 0 < σ ∧ η < κ ∧ 0 < τ ∧ 0 ≤ L ∧ 0 ≤ C ∧
        0 < ε ∧ 0 < A ∧ 0 ≤ B ∧ 0 < γ ∧
        ∀ᶠ t in atTop, ∃ P : Discrete.Partition (spacing t),
          (∀ k ∈ P.levels, ∀ s ≥ t₀, |s - t| ≤ k * τ + L →
            price (U t - U s) s ≤ changeError α d ε B ξ t) ∧
          P.Controls ν (U t) i.l i.f (price (U t)) t₀ t κ τ L C (testError α d A B ξ γ t) ∧
          Probe P ν (U t) p (width ξ σ t) (price (U t)) t₀ t κ τ L C (testError α d A B ξ γ t)) :
    ∀ i : Separate.Test, Speed.Bound (exponential (signal U) t₀ η) β
      (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  refine (all_bounds_iff hν hS _ _ _).mpr ?_
  intro i hn he
  obtain ⟨σ, κ, τ, L, C, ε, A, B, γ, hσ, hκ, hτ, hL, hC, hε, hA, hB, hγ, ht⟩ := h i hn he
  exact Contact.bound_of_mesh hν hS hp i hμ hR hcharge hσ hη hκ hτ hL hC hα hd hε hA hB
    hγ hξ hδ hδ₁ hβξ hK hv hU ht

theorem energies_of_bounds (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    {b : ℝ → ℝ} {m : FieldLaw 2 → ℝ}
    (hG : Equator.Global (clusterLaws ν S p) (timeAct p) m b t₀)
    (hη : 0 < η) (hβ : 0 < β)
    (hb : ∀ i : Separate.Test, Speed.Bound (exponential b t₀ η) β
      (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t)))) :
    ∀ i : Separate.Test, ∃ T, IntegrableOn (fun t => deriv (fun s => Separate.read i
      (law ν S (probeUnit ν S p) (spacing s))) t ^ 2) (Ioi T) ∧
      IntegrableOn (fun t => residual ν (spacing t) p i ^ 2) (Ioi T) := by
  intro i
  have hd := hG.integrable_deriv_sq hη hβ (hb i)
  obtain ⟨T, hT⟩ := (energy_iff hν hS hp i).mp hd
  obtain ⟨A, hA⟩ := hd
  exact ⟨max A T, hA.mono_set (Ioi_subset_Ioi (le_max_left _ _)),
    hT.mono_set (Ioi_subset_Ioi (le_max_right _ _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate
