module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Quartet

/-! Axis-normalized moving limits have a common joint reconstruction.
A bound on cylinder curvature additionally gives a uniform negative
plateau cumulant and strict negativity in every direction. Neither
argument requires any hypothesis on susceptibility growth. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction NonGaussian Filter
open QFTInfra.WightmanAxiom
open Length (Band first)
open Current (standardCurvature BoundedTwist)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}

/-- An explicit margin in the original axial unit. -/
theorem Realization.plateau_bound (h : Realization S b a z P) (hS : IsRawField S)
    {C : ℝ} (hC : 0 < C) (hb : ∀ n : ℕ, 1 ≤ n → standardCurvature n ≤ C) :
    ((1/128 : ℝ)^6)^2 / (16 * C) ≤ -fourthCumulant P first (fun _ => plateau) := by
  rw [div_le_iff₀' (by positivity : 0 < 16 * C)]
  have ht := ((h.unit.const_mul ((1/128 : ℝ)^6)).pow 2)
  rw [mul_one] at ht
  have hl := (Ratio.tendsto_fourthCumulant h.field first (fun _ => plateau)).neg.const_mul (16*C)
  refine le_of_tendsto_of_tendsto ht hl ?_
  filter_upwards [Tendsto.eventually_le_const zero_lt_one h.fine,
    (meshRadius_tendsto h.fine).eventually_ge_atTop 64] with j ha hj
  exact Reconstruction.axial_bound hS hC (b j) (a j) (fun _ => z j) ha hj (hb _ (by omega))

theorem Realization.negative_plateau (h : Realization S b a z P) (hS : IsRawField S)
    (ht : BoundedTwist) : fourthCumulant P first (fun _ => plateau) < 0 := by
  obtain ⟨C,hC,hb⟩ := ht
  exact neg_pos.mp (lt_of_lt_of_le (by positivity) (h.plateau_bound hS hC hb))

theorem Realization.strict_of_twist (h : Realization S b a z P) (hS : IsRawField S)
    (ht : BoundedTwist) :
    ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
      fourthCumulant P e f < 0 :=
  h.strict_quartet hS (h.negative_plateau hS ht)

theorem family_deficit (ht : BoundedTwist) :
    ∃ ε > (0 : ℝ), ∀ S : LatticeFamily, IsRawField S → ∀ P ∈ family S,
      ε ≤ -fourthCumulant P first (fun _ => plateau) := by
  obtain ⟨C,hC,hb⟩ := ht
  refine ⟨((1/128 : ℝ)^6)^2 / (16 * C),by positivity,?_⟩
  rintro S hS P ⟨b,a,z,h⟩
  exact h.plateau_bound hS hC hb

theorem family_reconstructs (hS : IsRawField S) (h : P ∈ family S) :
    ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)), Reconstructs P M W := by
  obtain ⟨b,a,z,h⟩ := h
  exact h.reconstructs hS

theorem family_regularLaw (hS : IsRawField S) (h : P ∈ family S) :
    FirstZero.RegularLaw P := by
  obtain ⟨b,a,z,h⟩ := h
  exact h.regularLaw hS

theorem family_strict (hS : IsRawField S) (ht : BoundedTwist) (h : P ∈ family S) :
    ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
      fourthCumulant P e f < 0 := by
  obtain ⟨b,a,z,h⟩ := h
  exact h.strict_of_twist hS ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
