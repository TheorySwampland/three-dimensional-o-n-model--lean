module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Piece.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Normalized insertion of a new deletion in the presence of older ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory Filter NonGaussian WallGate
open scoped Topology

open WallGate.Door

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D J K : Finset LatticeBond}
  {A B S I : Finset Site} {F G : Observable} {M δ : ℝ}

/-- Continuous positive tests of the observed finite set obey this comparison. -/
def Controls (ν : ProbabilityMeasure (SpinConfiguration 2)) (D K : Finset LatticeBond)
    (S : Finset Site) (M : ℝ) : Prop :=
  ∀ F : Observable, Continuous F → (∀ σ, 0 ≤ F σ) → DependsOn F (S : Set Site) →
    cut ν D F ≤ M * cut ν (D ∪ K) F

theorem Controls.restrict (h : Controls ν D K S M) (hs : A ⊆ S) : Controls ν D K A M :=
  fun _ hf hp hd => h _ hf hp (hd.mono (Finset.coe_subset.mpr hs))

theorem cut_one (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset LatticeBond) :
    cut ν D (fun _ => 1) = 1 := by
  simp only [cut, one_mul, integral_factor]

theorem cut_div (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset LatticeBond)
    (F : Observable) (c : ℝ) :
    cut ν D (fun σ => F σ / c) = cut ν D F / c := by
  simp only [cut, div_mul_eq_mul_div, integral_div]

theorem cut_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset LatticeBond)
    (F : Observable) :
    cut ν D F = (∫ σ, F σ * tilt D σ ∂ν.toMeasure) / mass ν D := by
  simp only [cut, factor, ← mul_div_assoc, integral_div, mass]

theorem cut_tilt (ν : ProbabilityMeasure (SpinConfiguration 2)) (hd : Disjoint D K) :
    cut ν D (tilt K) = mass ν (D ∪ K) / mass ν D := by
  rw [cut_eq]
  simp only [mass, tilt_union hd, mul_comm (tilt K _)]

theorem cut_tilt_pos (ν : ProbabilityMeasure (SpinConfiguration 2)) (hd : Disjoint D K) :
    0 < cut ν D (tilt K) := by
  rw [cut_tilt ν hd]
  exact div_pos (mass_pos _ _) (mass_pos _ _)

theorem insert_tilt (ν : ProbabilityMeasure (SpinConfiguration 2)) (hd : Disjoint D K)
    (F : Observable) :
    cut ν D (fun σ => F σ * tilt K σ) = cut ν (D ∪ K) F * cut ν D (tilt K) := by
  rw [cut_tilt ν hd, cut_eq, cut_eq, ← mul_div_assoc, div_mul_cancel₀ _ (mass_pos _ _).ne']
  simp only [mul_assoc, tilt_union hd, mul_comm (tilt K _)]

theorem cut_nonneg (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset LatticeBond)
    (hp : ∀ σ, 0 ≤ F σ) : 0 ≤ cut ν D F :=
  integral_nonneg fun σ => mul_nonneg (hp σ) (factor_pos _ _ _).le

theorem cut_integrable (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset LatticeBond)
    (hf : Continuous F) :
    Integrable (fun σ => F σ * factor ν D σ) ν.toMeasure :=
  (hf.fun_mul (continuous_factor ν D)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem cut_sub (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset LatticeBond)
    (hf : Continuous F) (hg : Continuous G) :
    cut ν D (fun σ => F σ - G σ) = cut ν D F - cut ν D G := by
  simp only [cut, sub_mul, integral_sub (cut_integrable ν D hf) (cut_integrable ν D hg)]

theorem cut_add (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset LatticeBond)
    (hf : Continuous F) (hg : Continuous G) :
    cut ν D (fun σ => F σ + G σ) = cut ν D F + cut ν D G := by
  simp only [cut, add_mul, integral_add (cut_integrable ν D hf) (cut_integrable ν D hg)]

theorem cut_const (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset LatticeBond)
    (a : ℝ) : cut ν D (fun _ => a) = a := by
  rw [cut, integral_const_mul, integral_factor, mul_one]

theorem cut_mono (D : Finset LatticeBond) (hf : Continuous F) (hg : Continuous G)
    (h : ∀ᵐ σ ∂ν.toMeasure, F σ ≤ G σ) : cut ν D F ≤ cut ν D G :=
  integral_mono_ae (cut_integrable ν D hf) (cut_integrable ν D hg)
    (h.mono fun σ he => mul_le_mul_of_nonneg_right he (factor_pos _ _ σ).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece
end
