module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window.Fold
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window.Uniform
import ONModel3D.StatisticalMechanics.ExternalField.Coordinate
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Preserve
import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Boundary
import Mathlib.Tactic

/-! Recovery of the missing sign from the common folded law. Only the
reference state is stationary. At zero field its spontaneous magnetization
vanishes by summability, and in positive field it has zero transverse
magnetization. Both conclusions transfer to arbitrary competing states. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window

open MeasureTheory
open ExternalField (unit IsFieldGibbs isFieldGibbs_zero)
open ExternalField.Recovery (replacement_eq replacement_positive ae_height_transfer)
open QuantumFieldTheory.SpinField.Critical.Replacement (ae_height_zero)
open PhaseDiagram (rotateLaw rotateLaw_injective rotateLaw_symm)
open scoped InnerProductSpace

variable {N : ℕ+} {β h : ℝ} {a j : Fin N}

theorem coordinate (hβ : 0 < β) (hh : 0 ≤ h)
    (hm : h = 0 → spontaneousMagnetization N β = 0)
    (haj : a ≠ j) (hl : Laplace β a j h) :
    ∃! μ : ProbabilityMeasure (SpinConfiguration N), IsFieldGibbs β (unit j) h μ := by
  obtain ⟨μ,ht,hμ⟩ := ExternalField.exists_stationary β j h
  refine ⟨μ,hμ,fun ν hν => ?_⟩
  have hp := hl.fold hν hμ
  rcases hh.eq_or_lt with he|hpos
  · subst h
    have hu : ⟪(unit j).val,(unit a).val⟫_ℝ = 0 := by
      simp [unit,EuclideanSpace.inner_single_left,haj.symm]
    have hz := ae_height_zero (unit a) hβ.le (hm rfl) ht (isFieldGibbs_zero.mp hμ)
    rw [← replacement_eq hβ.le hν hu fun S => ae_height_transfer hβ.le S hp (hz S),
      ← replacement_eq hβ.le hμ hu hz,← replacement_positive hβ.le (unit a) ν,
      hp,replacement_positive]
  exact ExternalField.Recovery.eq_of_positive hβ hpos haj ht hμ hν hp

theorem field (hβ : 0 < β) (hh : 0 < h) (haj : a ≠ j) (hl : Laplace β a j h)
    (e : Spin N) :
    ∃! μ : ProbabilityMeasure (SpinConfiguration N), IsFieldGibbs β e h μ := by
  obtain ⟨μ,hμ,hu⟩ := coordinate hβ hh.le (fun he => (hh.ne' he).elim) haj hl
  obtain ⟨U,rfl⟩ := ExternalField.exists_rotate_unit j e
  refine ⟨rotateLaw U μ,hμ.rotate U,fun ν hν => rotateLaw_injective U.symm ?_⟩
  have hg := hν.rotate U.symm
  rw [ExternalField.rotatePoint_symm] at hg
  rw [rotateLaw_symm]
  exact hu _ hg

theorem zero (hβ : 0 < β) (hs : β ∉ divergenceSet N) (haj : a ≠ j)
    (hl : Laplace β a j 0) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration N), IsGibbsState β ν ∧
      (∀ μ : ProbabilityMeasure (SpinConfiguration N), IsGibbsState β μ → μ = ν) ∧
      UniformLimit β ν := by
  have hN : 2 ≤ N.val := by
    have h : a.val ≠ j.val := fun h => haj (Fin.ext h)
    omega
  have hm : spontaneousMagnetization N β = 0 := by
    refine le_antisymm (le_of_not_gt fun hp => hs ?_) (PhaseDiagram.spontaneousMagnetization_mem_Icc N β).1
    obtain ⟨ht,hg,_⟩ := PhaseDiagram.isotropicState_spec N β
    exact ⟨hβ,_,ht,hg,PhaseDiagram.Threshold.closure_not_summable hN
      (subset_closure (show β ∈ PhaseDiagram.Threshold.ordered N from ⟨hβ,hp⟩))⟩
  obtain ⟨ν,hν,hu⟩ := coordinate hβ le_rfl (fun _ => hm) haj hl
  have hv : ∀ μ, IsGibbsState β μ → μ = ν :=
    fun _ hμ => hu _ (isFieldGibbs_zero.mpr hμ)
  exact ⟨ν,isFieldGibbs_zero.mp hν,hv,uniform hv⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window
