module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Squeeze
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration.Source
import UniqueCFT.Conformal.Tube.Ordered

/-! A positive reference pair supplies a patch for each neutral
degree. The patch lies entirely inside the unit ball so that the
same exterior error estimate applies throughout. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Collision Filter NonGaussian QFTInfra.Foundation
open Equator.Rigid (line)
open Heat.Sign (cosine)
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Reheat.Reconstruction (ends)
open Reheat.Sparse (Patch)
open UniqueCFT.Tube (ordered_nonempty ordered_injective)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ}
    {u : ℕ → ℕ} {k : ℕ} {t : ℝ} {P Q : FieldLaw 2}

theorem inside_patch (k : ℕ) :
    Patch {X : Config 2 (k+k) | Function.Injective X ∧ ∀ j, ‖X j‖ < 1} := by
  obtain ⟨Y,hY⟩ := ordered_nonempty (k+k)
  let r := (‖Y‖ + 1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  let X := r • Y
  have hi : Function.Injective X := fun _ _ e =>
    ordered_injective hY (smul_right_injective _ hr.ne' e)
  have hx (j) : ‖X j‖ < 1 := by
    change ‖r • Y j‖ < 1
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact (inv_mul_lt_iff₀ (by positivity : 0 < ‖Y‖ + 1)).mpr (by
      rw [mul_one]
      exact (norm_le_pi_norm _ _).trans_lt (lt_add_one _))
  refine ⟨fun _ hz => hz.1,X,hi,?_⟩
  have he : ∀ᶠ Z in 𝓝 X, ∀ j, ‖Z j‖ < 1 :=
    eventually_all.mpr fun j =>
      ((continuous_apply j).norm.tendsto X).eventually_lt_const (hx j)
  filter_upwards [(UniqueCFT.isOpen_distinct_config _).eventually_mem hi,he] with Z hz he'
  exact subset_closure ⟨hz,he'⟩

theorem positive_patch (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto T atTop atTop) (ht : 0 ≤ t) (h : HeatedLimit ν S p T t u Q P)
    (hP : 0 < Reheat.profile P 1) (hk : 1 ≤ k) :
    ∃ W : Set (Config 2 (k+k)), Patch W ∧
      ∀ X ∈ W, (∀ j, ‖X j‖ < 1) ∧ 0 < cosine P (ends k) X := by
  have hi : Function.Injective (![axisPoint 1,0] : Config 2 2) :=
    Matrix.injective_pair_iff_ne.mpr (axis_ne one_pos)
  have hl : line P 1 ≠ 0 := (pos_of_mul_pos_right
    (hP.trans_eq (Reheat.Axis.component P one_pos)) zero_le_two).ne'
  obtain ⟨_,_,hr,hm,ha⟩ := Anchor.reconstructs hS hT ht h hi hl
  obtain ⟨x,⟨hx,hx'⟩,hne⟩ := (inside_patch k).nonzero (Anchor.tracks hS hT ht h hν hp)
    hr hm ha hi (a := ![0,0]) hl hk
  rw [Anchor.cosine P _ hx] at hne
  have hp' : 0 < cosine P (ends k) x :=
    lt_of_le_of_ne (Heat.Sign.nonneg hν hS hp h hT ht _ hx) hne.symm
  let W := {Z : Config 2 (k+k) | Function.Injective Z ∧
    (∀ j, ‖Z j‖ < 1) ∧ 0 < cosine P (ends k) Z}
  refine ⟨W,⟨fun _ hz => hz.1,x,hx,?_⟩,fun _ hz => hz.2⟩
  have he : ∀ᶠ Z in 𝓝 x, ∀ j, ‖Z j‖ < 1 :=
    eventually_all.mpr fun j =>
      ((continuous_apply j).norm.tendsto x).eventually_lt_const (hx' j)
  have hc := Heat.Sign.cosine_continuousAt hν hS hp h hT ht (ends k) hx
  filter_upwards [(UniqueCFT.isOpen_distinct_config _).eventually_mem hx,he,
    hc.tendsto.eventually_const_lt hp'] with Z hz he' hc'
  exact subset_closure (show Z ∈ W from ⟨hz,he',hc'⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
