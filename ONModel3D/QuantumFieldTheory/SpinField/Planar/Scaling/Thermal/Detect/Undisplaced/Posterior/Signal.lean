module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Signal.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row

/-! A smeared field is controlled in every row, with its symmetries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Posterior

section

variable {β : ℝ}

open MeasureTheory NonGaussian Critical

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {s : Finset Site} {w : Site → ℝ} {B : ℝ} {r : ℕ}

theorem controlled_field (hν : Row β ν)
    (hB : Signal.variance ν s w ≤ B) (hs : s ⊆ box r)
    (hμ : Mesh.Grid.Input β ν r μ) (i : Fin 2) :
    Controlled μ (Signal.rate B) (max 2 B) (Signal.field s w i) := by
  have hf := Signal.continuous_field s w i
  have hg : Continuous fun σ => Real.exp (Signal.rate B * (Signal.field s w i σ)^2) :=
    (continuous_const.mul (hf.pow 2)).rexp
  refine ⟨hf.measurable, (hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _),
    ?_, hg.integrable_of_hasCompactSupport (.of_compactSpace _), ?_⟩
  · apply le_trans _ (hB.trans (le_max_right _ _))
    rcases hμ with rfl | ⟨k, hk, rfl⟩
    · simpa using Signal.integral_even_le hν s w i 1
    · have ht : s ⊆ box (4 * k) := hs.trans (Cut.box_subset (by omega))
      simpa [freeCube] using Signal.integral_even_volume_le hν ht w i 1
  · apply le_trans _ (le_max_left _ _)
    rcases hμ with rfl | ⟨k, hk, rfl⟩
    · exact Signal.integral_exp_sq hν hB i
    · exact Signal.integral_exp_sq_freeCube hν hB (hs.trans (Cut.box_subset hk)) i

end

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory QFTInfra.Foundation Matrix
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open QFTInfra.LatticeMaximalCorrelation renaming signedPermutation → legacyPerm

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem shift_preserving (hν : Row β ν) (u : Site) :
    MeasurePreserving (shift u) ν.toMeasure ν.toMeasure :=
  hν.reflected.stationary u

theorem reflect_preserving (hν : Row β ν) :
    MeasurePreserving reflect ν.toMeasure ν.toMeasure := by
  have he : legacyPerm (Equiv.refl _) (fun _ => -1) = Neg.neg := by
    funext x i
    simp [legacyPerm]
  have hp := hν.reflected.cubic (Equiv.refl _) (fun _ => -1) (fun _ => .inr rfl)
  rw [he] at hp
  exact hp

end

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory Mesh.Grid
open QFTInfra.Foundation ProbabilityTheory

variable {I J : Type} [Fintype I] [Fintype J] {ν : Law}
    {T : Table I} {U : Table J} {f : I ≃ J}
    {τ : SpinConfiguration 2 ≃ᵐ SpinConfiguration 2} {a : Axis → ℝ}

open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

theorem centered_translate (hν : Row β ν) (u : Site) (f : I ≃ J)
    (hr : U.root = f T.root) (hp : ∀ i, U.pos (f i) = T.pos i)
    (hs : ∀ i j σ, U.signal (f i, j) (moveSpin u σ) = T.signal (i, j) σ)
    (hv : ∀ i b j σ, U.velocity (f i) b j (moveSpin u σ) = T.velocity i b j σ)
    (M : ℝ) (p : Part) (σ : SpinConfiguration 2) :
    centered ν (root ν M p U) (moveSpin u σ) = centered ν (root ν M p T) σ :=
  (matches_shift u f hr hp hs hv).centered_eq (shift_preserving hν u) M p σ

theorem centered_reflect (hν : Row β ν) (f : I ≃ J)
    (hr : U.root = f T.root) (hp : ∀ i, U.pos (f i) = -T.pos i)
    (hs : ∀ i j σ, U.signal (f i, j) (σ ∘ Neg.neg) = T.signal (i, j) σ)
    (hv : ∀ i b j σ, U.velocity (f i) b j (σ ∘ Neg.neg) = parity b * T.velocity i b j σ)
    (M : ℝ) (p : Part) (σ : SpinConfiguration 2) :
    centered ν (root ν M p U) (σ ∘ Neg.neg) = centered ν (root ν M p T) σ :=
  (matches_reflect f hr hp hs hv).centered_eq (reflect_preserving hν) M p σ

end

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory Mesh.Grid
open QFTInfra.Foundation ProbabilityTheory

open StatisticalMechanics InformationTheory
open scoped ProbabilityTheory ENNReal

variable {I J : Type} [Fintype I] [Fintype J] {ν : Law} {d : ℝ}
    {S : I × Fin 2 → Observable} {V : I → Axis → Fin 2 → Observable}
    {T : J × Fin 2 → Observable} {W : J → Axis → Fin 2 → Observable}

variable (β) in
def boundaryRecords (Λ : Finset Site) (hS : ∀ u, Measurable (S u))
    (hV : ∀ i b j, Measurable (V i b j)) (i : I) (b : Axis) :
    Kernel (Source I) Record :=
  records (P := fun p : Source I => updateLaw β Λ p.1)
    ((specification 2 β Λ).comap Prod.fst measurable_fst) (fun _ => rfl)
    hS hV i b (p := id) measurable_id

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior
end
