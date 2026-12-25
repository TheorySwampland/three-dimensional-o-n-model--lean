module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Internal
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutThreshold

/-! The two blocks of a finite sum of spins with real weights, discovery/front.md.
A window of compact support gives such a sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {N : ℕ+}

/-- The square length of the plane `(i, j)` of a weighted sum. -/
def plane (S : Finset Site) (f : Site → ℝ) (i j : Fin N) (σ : SpinConfiguration N) : ℝ :=
  weightedSpin S f σ i ^ 2 + weightedSpin S f σ j ^ 2

/-- Minus the square length of the other components of a weighted sum. -/
def others (S : Finset Site) (f : Site → ℝ) (i j : Fin N) (σ : SpinConfiguration N) : ℝ :=
  -∑ k with k ≠ i ∧ k ≠ j, weightedSpin S f σ k ^ 2

theorem continuous_plane (S : Finset Site) (f : Site → ℝ) (i j : Fin N) :
    Continuous (plane S f i j) :=
  ((continuous_weightedSpin_apply N S f i).pow 2).add
    ((continuous_weightedSpin_apply N S f j).pow 2)

theorem continuous_others (S : Finset Site) (f : Site → ℝ) (i j : Fin N) :
    Continuous (others S f i j) :=
  (continuous_finsetSum _ fun k _ => (continuous_weightedSpin_apply N S f k).pow 2).neg

theorem integrable (ν : ProbabilityMeasure (SpinConfiguration N)) {F : SpinConfiguration N → ℝ}
    (hF : Continuous F) : Integrable F ν.toMeasure :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem mean_add {ν : ProbabilityMeasure (SpinConfiguration N)} {F G : SpinConfiguration N → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    (∫ σ, (F σ + G σ) ∂ν.toMeasure) = (∫ σ, F σ ∂ν.toMeasure) + ∫ σ, G σ ∂ν.toMeasure :=
  integral_add (integrable ν hF) (integrable ν hG)

theorem mean_sum {ν : ProbabilityMeasure (SpinConfiguration N)} {ι : Type*} (A : Finset ι)
    {F : ι → SpinConfiguration N → ℝ} (hF : ∀ k, Continuous (F k)) :
    (∫ σ, (∑ k ∈ A, F k σ) ∂ν.toMeasure) = ∑ k ∈ A, ∫ σ, F k σ ∂ν.toMeasure :=
  integral_finsetSum _ fun k _ => integrable ν (hF k)

theorem link_comm (ν : ProbabilityMeasure (SpinConfiguration N)) (F G : SpinConfiguration N → ℝ) :
    link ν.toMeasure F G = link ν.toMeasure G F := by
  simp only [link, mul_comm]

theorem link_add_const (ν : ProbabilityMeasure (SpinConfiguration N))
    {F G : SpinConfiguration N → ℝ} (hF : Continuous F) (hG : Continuous G) (c : ℝ) :
    link ν.toMeasure F (fun σ => G σ + c) = link ν.toMeasure F G := by
  have h1 : (∫ σ, F σ * (G σ + c) ∂ν.toMeasure) =
      (∫ σ, F σ * G σ ∂ν.toMeasure) + (∫ σ, F σ ∂ν.toMeasure) * c := by
    simp only [mul_add]
    rw [← integral_mul_const]
    exact integral_add (integrable ν (hF.mul hG)) (integrable ν (hF.mul continuous_const))
  have h2 : (∫ σ, (G σ + c) ∂ν.toMeasure) = (∫ σ, G σ ∂ν.toMeasure) + c := by
    refine (integral_add (integrable ν hG) (integrable ν continuous_const)).trans ?_
    rw [integral_const, probReal_univ, one_smul]
  rw [link, link, h1, h2]
  ring

/-- The weights of a window at the radius `R`. -/
def weight (φ : RealTest) (R : ℕ) (x : Site) : ℝ := φ (latticePoint ((R:ℝ)⁻¹) x)

/-- The sites which a window of compact support sees. -/
theorem exists_sites {φ : RealTest} (hφ : HasCompactSupport (⇑φ)) {R : ℕ} (hR : 0 < R) :
    ∃ S : Finset Site, (∀ x ∉ S, weight φ R x = 0) ∧
      ∀ (i : Fin N) (σ : SpinConfiguration N), windowField φ i R σ = weightedSpin S (weight φ R) σ i := by
  obtain ⟨M, hM⟩ := hφ.isCompact.isBounded.exists_norm_le
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  let S : Finset Site := Finset.Icc (fun _ => -(⌈M * R⌉₊ : ℤ)) (fun _ => (⌈M * R⌉₊ : ℤ))
  have hz : ∀ x ∉ S, weight φ R x = 0 := by
    intro x hx
    by_contra hne
    refine hx (Finset.mem_Icc.mpr ⟨fun k => ?_, fun k => ?_⟩) <;>
    · have h1 := hM _ (subset_tsupport _ (Function.mem_support.mpr hne))
      have h2 := (norm_le_pi_norm _ k).trans h1
      have h3 : |(x k : ℝ)| ≤ M * R := by
        have h4 : ‖(latticePoint ((R:ℝ)⁻¹) x) k‖ = |(x k : ℝ)| / R := by
          simp [latticePoint, div_eq_inv_mul]
        rw [h4, div_le_iff₀ hR'] at h2
        exact h2
      have h5 := abs_le.mp (h3.trans (Nat.le_ceil _))
      have h6 : -((⌈M * R⌉₊ : ℤ) : ℝ) ≤ (x k : ℝ) := by exact_mod_cast h5.1
      have h7 : (x k : ℝ) ≤ ((⌈M * R⌉₊ : ℤ) : ℝ) := by exact_mod_cast h5.2
      first | exact_mod_cast h6 | exact_mod_cast h7
  refine ⟨S, hz, fun i σ => ?_⟩
  rw [weightedSpin_apply, windowField]
  exact tsum_eq_sum fun x hx => by
    change weight φ R x * _ = 0
    rw [hz x hx, zero_mul]

theorem front_eq {φ : RealTest} {R : ℕ} {S : Finset Site} {i j : Fin N}
    (hS : ∀ (i : Fin N) (σ : SpinConfiguration N),
      windowField φ i R σ = weightedSpin S (weight φ R) σ i) :
    front φ i j R = plane S (weight φ R) i j := funext fun σ => by
  simp only [front, plane, hS]

theorem rest_eq {φ : RealTest} {R : ℕ} {S : Finset Site} {i j : Fin N}
    (hS : ∀ (i : Fin N) (σ : SpinConfiguration N),
      windowField φ i R σ = weightedSpin S (weight φ R) σ i) :
    rest φ i j R = others S (weight φ R) i j := funext fun σ => by
  simp only [rest, others, hS]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
