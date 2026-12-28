module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular.Allowance

/-! A common speed estimate for all separated magnetic words. The
reference error can grow polynomially at infinity and at the diagonal.
Neither the rate nor the smoothing exponent depends on the word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular

open Critical NonGaussian MeasureTheory Filter Set Stress.Fixed
open Speed (spacing exponential)
open Discrete (Raw signal)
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
    (h : ∀ i : Separate.Test, 0 < i.n → (∀ j, Even (Finset.univ.filter fun l => i.l l = j).card) →
      ∃ (k : ℕ) (σ κ τ L C ε A B γ : ℝ), 0 < σ ∧ η < κ ∧ 0 < τ ∧ 0 ≤ C ∧
        0 < ε ∧ 0 < A ∧ 0 ≤ B ∧ 0 < γ ∧
        ∀ᶠ t in atTop, Joint ν U p i (word ν i.n) (pair ν k) t₀ α d ε A B ξ γ κ τ L C σ t) :
    ∀ i : Separate.Test, Speed.Bound (exponential (signal U) t₀ η) β
      (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  obtain ⟨u, V, _, hu, _, hV, _, hreg, _⟩ :=
    Record.Axis.both_of_charge_history hν hμ hR hcharge
  refine (all_bounds_iff hν hS _ _ _).mpr ?_
  intro i hn he
  obtain ⟨k, σ, κ, τ, L, C, ε, A, B, γ, hσ, hκ, hτ, hC, hε, hA, hB, hγ, ht⟩ := h i hn he
  exact bound_of_mesh hν hS hp i (word_summed hν i)
    (pair_summed hν (by linarith : 1 < 3 / 2 + u) hV hreg p k)
    hμ hR hcharge hσ hη hκ hτ hC hα hd hε hA hB hγ hξ hδ hδ₁ hβξ hK hv hU ht

theorem energy (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hμ : 0 < μ) (hR : 1 ≤ R)
    (hcharge : ∀ᶠ j : ℕ in atTop, Charge.Regular (Charge.mass ν) μ R (2 ^ j))
    {b : ℝ → ℝ} {m : FieldLaw 2 → ℝ}
    (hG : Equator.Global (clusterLaws ν S p) (timeAct p) m b t₀) (hη : 0 < η) (hβ : 0 < β)
    (hb : ∀ i : Separate.Test, Speed.Bound (exponential b t₀ η) β
      (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))))
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) {σ : ℝ} (hσ : 0 < σ) (i : Separate.Test) :
    ∃ T, IntegrableOn (fun t => deriv (fun s => Separate.read i
        (law ν S (probeUnit ν S p) (spacing s))) t ^ 2) (Ioi T) ∧
      IntegrableOn (fun t => residual ν (spacing t) p i ^ 2) (Ioi T) ∧
      IntegrableOn (fun t => Tail.reading ν p i ξ σ t ^ 2) (Ioi T) ∧
      IntegrableOn (fun t => residual ν (spacing t) p i - Tail.reading ν p i ξ σ t) (Ioi T) := by
  obtain ⟨u, V, _, hu, _, hV, _, hreg, _⟩ :=
    Record.Axis.both_of_charge_history hν hμ hR hcharge
  obtain ⟨T, hd, hr⟩ := energies_of_bounds hν hS hp hG hη hβ hb i
  obtain ⟨A, ha⟩ := (Tail.reading_energy hν hS hp i hμ hR hcharge hξ hξ₁ hσ).mp ⟨T, hd⟩
  obtain ⟨B, hg, _⟩ := Tail.integrable_gap hν hS hp i hξ hξ₁ hσ
    (by positivity : 0 < 3 / 2 + u) hV.le (Eventually.of_forall fun _ => hreg _)
  have ht : T ≤ max T (max A B) := le_max_left _ _
  have ha' : A ≤ max T (max A B) := (le_max_left _ B).trans (le_max_right _ _)
  have hb' : B ≤ max T (max A B) := (le_max_right A _).trans (le_max_right _ _)
  refine ⟨_, hd.mono_set (Ioi_subset_Ioi ht), hr.mono_set (Ioi_subset_Ioi ht),
    ha.mono_set (Ioi_subset_Ioi ha'), ?_⟩
  simp only [Tail.reading_eq]
  exact hg.mono_set (Ioi_subset_Ioi hb')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular
