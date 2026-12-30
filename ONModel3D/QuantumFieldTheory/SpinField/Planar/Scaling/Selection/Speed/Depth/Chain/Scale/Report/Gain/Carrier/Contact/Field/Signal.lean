module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Turn.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Decay.Covariance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Turn.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Plane.Lower
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The centred averaged reading as a continuous function. It is the same
in every direction, so its pairing with a reflection is the mirror norm. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Filter Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open Pinned (reflected centre readingMap readingMap_apply)
open QFTInfra.LatticeMaximalCorrelation (axisReflection signedPermutation)
open Stress.Fixed.Construction.Displacement (Invariant)
open Stress.Fixed.Shell (mirror)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- The centred reading as a continuous function. -/
@[expose] def signal (ν : ProbabilityMeasure Ω) (m : ℕ) : C(Ω,ℝ) := centre ν (readingMap m)

theorem signal_apply (ν : ProbabilityMeasure Ω) (m : ℕ) (σ : Ω) : signal ν m σ = centred ν m σ := by
  change readingMap m σ - (∫ τ, readingMap m τ ∂ν.toMeasure) = _
  simp only [readingMap_apply]
  rfl

theorem signal_invariant (ν : ProbabilityMeasure Ω) (m : ℕ) : Invariant (signal ν m) := by
  intro O σ τ h
  have he : τ = rotateConfig O σ := funext fun x => Subtype.ext (h x)
  rw [he,signal_apply,signal_apply,centred,centred]
  simp only [reading,corner,logZ_rotate]

private theorem signal_signed (ν : ProbabilityMeasure Ω) (m : ℕ) (π : Equiv.Perm (Fin 3)) {ε : Fin 3 → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (σ : Ω) : signal ν m (σ ∘ signedPermutation π ε) = signal ν m σ := by
  have he : σ ∘ signedPermutation π ε = (σ ∘ fun x i => ε i * x i) ∘ axes π := rfl
  rw [signal_apply,signal_apply,centred,centred,he,reading_axes,reading_signs m hε]

/-- The reading looks the same in every direction. -/
theorem reflected_mirror (hν : IsFreeBoundaryState betaChi ν) (m : ℕ) (j : Fin 3) {e : ℤ}
    (he : e = 1 ∨ e = -1) (n : ℕ) : reflected ν (signal ν m) j (e*(2*n)) ≤ mirror ν (signal ν m) n ^ 2 := by
  let X := signal ν m
  let g := signedPermutation (Equiv.swap 2 j) fun _ => e
  have hX (σ : Ω) : X (σ ∘ g) = X σ := signal_signed ν m _ (fun _ => he) σ
  have hp := (Threshold.reflected hν).1.cubic (Equiv.swap 2 j) (fun _ => e) fun _ => he
  have hs : e*e = 1 := by rcases he with h | h <;> rw [h] <;> rfl
  have hg (x : Site) : axisReflection 2 (2*n) (g x) = g (axisReflection j (e*(2*n)) x) := by
    funext i
    simp only [g,axisReflection,signedPermutation]
    by_cases hi : i = 2
    · subst hi
      rw [Function.update_self,Equiv.swap_apply_left,Function.update_self]
      linear_combination (-(2*n:ℤ)) * hs
    · have hj : Equiv.swap 2 j i ≠ j := fun hh => hi (by
        have := congrArg (Equiv.swap 2 j) hh
        rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this)
      rw [Function.update_of_ne hi,Function.update_of_ne hj]
      rfl
  let Z : C(Ω,ℝ) := X * X.comp ⟨fun σ => σ ∘ axisReflection j (e*(2*n)),continuous_pi fun _ => continuous_apply _⟩
  have hh := integral_map hp.aemeasurable Z.continuous.aestronglyMeasurable (μ := ν.toMeasure)
  rw [hp.map_eq] at hh
  have hI : reflected ν X j (e*(2*n)) = ∫ σ, X σ * X (σ ∘ axisReflection 2 (2*n)) ∂ν.toMeasure := by
    refine hh.trans (integral_congr_ae (.of_forall fun σ => ?_))
    change X (σ ∘ g) * X ((σ ∘ g) ∘ axisReflection j (e*(2*n))) = X σ * X (σ ∘ axisReflection 2 (2*n))
    rw [hX,← hX (σ ∘ axisReflection 2 (2*n))]
    refine congrArg (X σ * X ·) (funext fun x => ?_)
    exact congrArg σ (hg x).symm
  change reflected ν X j (e*(2*n)) ≤ _
  rw [hI,mirror]
  rcases le_total 0 (∫ σ, X σ * X (σ ∘ axisReflection 2 (2*n)) ∂ν.toMeasure) with h₀ | h₀
  · exact (Real.sq_sqrt h₀).ge
  · exact h₀.trans (sq_nonneg _)

theorem square_prior (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
    (∫ σ, |centred ν m σ|^2 ∂ν.toMeasure) ≤ C*height ν 2 m^2 := by
  obtain ⟨C,hC,h⟩ := free_prior hν
  refine ⟨C,hC,fun m => ?_⟩
  have hs := (supported_centred ν m).mono (Nat.mul_le_mul_right (2*m+1) (show 5 ≤ 32 by norm_num))
  obtain ⟨B,hB⟩ := hs.bounded
  have h₂ : Supported (32*(2*m+1)) fun σ => |centred ν m σ|^2 :=
    ⟨hs.measurable.abs.pow_const 2,⟨B^2,fun σ => by
      rw [abs_pow,abs_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB σ) 2⟩,fun σ τ he => by rw [hs.depends he]⟩
  have h₁ := h (32*(2*m+1)) _ (by omega) h₂
  simp only [abs_pow,abs_abs] at h₁
  rw [height_power ν two_pos]
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
