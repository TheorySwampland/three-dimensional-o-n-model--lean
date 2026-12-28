module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Velocity

/-! A fixed observed word and its reference pair share one physical
tensor. Local Ward and free-wall estimates give the speed bound. Global
control of the same wall signal then gives a common tail of finite
square integral for both the speed and the raw lattice residual. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate

open Critical NonGaussian MeasureTheory Filter Set Stress.Fixed
open Discrete
open Speed (spacing exponential)
open Equator.Orbit (timeAct)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {m : FieldLaw 2 → ℝ} {U : ℝ → Raw} {t₀ α d ε A B ξ γ κ τ L C K : ℝ}

/-- The two rates can be chosen independently of all powers lost in
the lattice approximations. The pressure and the observation order
affect the constants but impose no restriction on the amplitude of
the common local coefficient. -/
theorem speed_and_energy (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test)
    (hG : Equator.Global (clusterLaws ν S p) (timeAct p) m (signal U) t₀)
    (hκ : 0 < κ) (hτ : 0 < τ) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hα : 0 < α) (hd : 0 < d) (hε : 0 < ε) (hA : 0 < A) (hB : 0 ≤ B) (hγ : 0 < γ)
    (hξ : 0 < ξ) (hδ : ξ < 1 / 200 * (α / 20) * d) (hδ₁ : 1 / 200 * (α / 20) * d < 1)
    (hK : ∀ t ≥ t₀, signal U t ≤ K)
    (hv : ∀ s ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => U s σ i j))
    (hU : ∀ᶠ t in atTop, ∃ r D, Construction.Mesh.Local ν (U t) r D)
    (h : ∀ᶠ t in atTop, ∃ P : Discrete.Partition (spacing t),
      (∀ k ∈ P.levels, ∀ s ≥ t₀, |s - t| ≤ k * τ + L →
        price (U t - U s) s ≤ changeError α d ε B ξ t) ∧
      P.Controls ν (U t) i.l i.f (price (U t)) t₀ t κ τ L C (testError α d A B ξ γ t) ∧
      P.Controls ν (U t) (fun _ => 0) (fun _ : Fin 2 => p) (price (U t))
        t₀ t κ τ L C (testError α d A B ξ γ t)) :
    let G := fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))
    Speed.Bound (exponential (signal U) t₀ (κ / 2)) (ξ / 2) G ∧
      ∃ T, IntegrableOn (fun t => deriv G t ^ 2) (Ioi T) ∧
        IntegrableOn (fun t => residual ν (spacing t) p i ^ 2) (Ioi T) := by
  have hb := bound_of_mesh hν hS hp i (half_pos hκ).le (half_lt_self hκ) hτ hL hC
    hα hd hε hA hB hγ hξ hδ hδ₁ (half_lt_self hξ) hK hv hU h
  have hd' := hG.integrable_deriv_sq (half_pos hκ) (half_pos hξ) hb
  obtain ⟨T, hT⟩ := (energy_iff hν hS hp i).mp hd'
  obtain ⟨R, hR⟩ := hd'
  exact ⟨hb, max R T, hR.mono_set (Ioi_subset_Ioi (le_max_left _ _)),
    hT.mono_set (Ioi_subset_Ioi (le_max_right _ _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate
