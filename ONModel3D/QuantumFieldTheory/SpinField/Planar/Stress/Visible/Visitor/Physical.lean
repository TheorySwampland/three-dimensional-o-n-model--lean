module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Linear

/-!
# Fixed positive widths at a prescribed observation radius

The magnetic unit stays at the sampling mesh. A bounded polarization
takes exactly one factor of its entrywise bound in the prediction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Shell.Visitor (physical UnitTest)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2}
    {W : JointDistribution 2 (Fin 2)} {Δ B E r δ : ℝ} {n : ℕ → ℕ}

theorem normalize {A : Tensor} (hA : A.IsSymm) (hE : 0 ≤ E)
    (hb : ∀ i j : Fin 3, |A i j| ≤ E) :
    ∃ U : Tensor, UnitTest U ∧ A = E • U := by
  rcases hE.eq_or_lt with h|h
  · subst E
    have ha : A = 0 := Matrix.ext fun i j => abs_nonpos_iff.mp (hb i j)
    exact ⟨A,⟨hA,fun i j => (hb i j).trans zero_le_one⟩,by rw [zero_smul,ha]⟩
  refine ⟨E⁻¹ • A,⟨hA.smul _,?_⟩,(smul_inv_smul₀ h.ne' A).symm⟩
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr h),
    inv_mul_eq_div,div_le_one h]
  exact hb i j

theorem physical_smul (Δ B : ℝ) (z : Spacing → Spacing) (a : Spacing) (s : ℕ+)
    (t : ℝ) (A : Tensor) :
    physical Δ B z a s (t • A) = t • physical Δ B z a s A := by
  funext σ
  simp only [physical,stress,weight_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  ring

def Fits (n : ℕ → ℕ) (z : Spacing → Spacing) (Δ B E r δ : ℝ) : Prop :=
  ∀ᶠ j in atTop,
    (Shell.Visitor.width δ (mesh (n j))).val ≤ ⌊r*n j⌋₊ ∧
      ∀ A, UnitTest A →
        prediction (physical Δ B z (mesh (n j)) (Shell.Visitor.width δ (mesh (n j))) A)
          ⌊r*n j⌋₊ ≤ E * r ^ (-(3:ℝ))

theorem fits_width (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (hn : Tendsto n atTop atTop) :
    ∃ E : ℝ, 0 < E ∧ ∀ r : ℝ, 0 < r → ∀ᶠ δ : ℝ in 𝓝[>] 0, Fits n z Δ B E r δ := by
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  obtain ⟨E,hE,hb⟩ := Shell.Visitor.fixed_moving hν hS h ht B ha
  refine ⟨E,hE,?_⟩
  intro r hr
  filter_upwards [hb r hr,Ioo_mem_nhdsGT hr] with δ hδ hsmall
  have hw : Tendsto (fun j => (mesh (n j)).val *
      ((Shell.Visitor.width δ (mesh (n j))).val : ℝ)) atTop (𝓝 δ) :=
    Shell.Visitor.spread_tendsto ha hsmall.1
  have hr' := PointSource.fraction_limit hn hr
  filter_upwards [hδ,hw.eventually_lt hr' hsmall.2,
    hr'.eventually_const_le (half_lt_self hr),hr'.eventually_le_const (lt_add_one r)]
    with j h1 h2 h3 h4
  exact ⟨Nat.cast_le.mp (le_of_mul_le_mul_left h2.le (mesh (n j)).property),h1 _ h3 h4⟩

theorem Fits.bound (hf : Fits n z Δ B E r δ)
    {A : Tensor} {U : ℝ} (hA : A.IsSymm) (hU : 0 ≤ U)
    (hb : ∀ i j : Fin 3, |A i j| ≤ U) :
    ∀ᶠ j in atTop, prediction
      (physical Δ B z (mesh (n j)) (Shell.Visitor.width δ (mesh (n j))) A)
        ⌊r*n j⌋₊ ≤ U * (E * r ^ (-(3:ℝ))) := by
  obtain ⟨T,hT,rfl⟩ := normalize hA hU hb
  filter_upwards [hf] with j hj
  rw [physical_smul,prediction_smul,abs_of_nonneg hU]
  exact mul_le_mul_of_nonneg_left (hj.2 T hT) hU

theorem Fits.support (hf : Fits n z Δ B E r δ) (A : Tensor) :
    ∀ᶠ j in atTop, DependsOn
      (physical Δ B z (mesh (n j)) (Shell.Visitor.width δ (mesh (n j))) A)
        (box ⌊r*n j⌋₊ : Set Site) := by
  filter_upwards [hf] with j hj
  exact (Shell.Visitor.physical_local ..).mono
    (Finset.coe_subset.mpr (Critical.Cut.box_subset hj.1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
