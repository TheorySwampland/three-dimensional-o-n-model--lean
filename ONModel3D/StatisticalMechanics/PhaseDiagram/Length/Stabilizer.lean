module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Haar
import Mathlib.MeasureTheory.Group.Integral

/-! Averaging over orthogonal transformations fixing a coordinate axis.
The inverse convention in `spinAction` turns a change of the input vector
into a left translation of the subgroup variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory TopologicalSpace

variable {N : ℕ+}

theorem spinAction_mul_apply (g h : SpinGroup N) (x : SpinSpace N) :
    spinAction (g * h) x = spinAction h (spinAction g x) := by
  rw [spinAction, mul_inv_rev, map_mul]
  rfl

theorem continuous_spinAction_apply (N : ℕ+) :
    Continuous fun p : SpinGroup N × SpinSpace N => spinAction p.1 p.2 := by
  have hu : Continuous fun p : SpinGroup N × SpinSpace N => (p.1⁻¹).val :=
    continuous_subtypeVal.comp (continuous_inv.comp continuous_fst)
  exact hu.clm_apply continuous_snd

def fixGroup (i : Fin N) : Subgroup (SpinGroup N) where
  carrier := {g | spinAction g (EuclideanSpace.single i 1) = EuclideanSpace.single i 1}
  one_mem' := by
    change spinAction 1 (EuclideanSpace.single i 1) = _
    rw [spinAction, inv_one, map_one]
    rfl
  mul_mem' := by
    intro g h hg hh
    change spinAction (g * h) (EuclideanSpace.single i 1) = _
    rw [spinAction_mul_apply, hg]
    exact hh
  inv_mem' := by
    intro g hg
    change spinAction g⁻¹ (EuclideanSpace.single i 1) = _
    apply (spinAction g).injective
    rw [← spinAction_mul_apply, inv_mul_cancel, hg]
    simp [spinAction]

theorem isClosed_fixGroup (i : Fin N) : IsClosed (fixGroup i : Set (SpinGroup N)) :=
  isClosed_eq ((continuous_spinAction_apply N).comp (continuous_id.prodMk
    (continuous_const (y := EuclideanSpace.single i 1)))) continuous_const

instance fixGroupCompact (i : Fin N) : CompactSpace (↥(fixGroup i)) :=
  isCompact_iff_compactSpace.mp (isClosed_fixGroup i).isCompact

def uniformFix (i : Fin N) : ProbabilityMeasure (↥(fixGroup i)) :=
  ⟨Measure.haarMeasure ⊤, ⟨by
    simpa only [PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts (↥(fixGroup i)))))⟩⟩

instance (i : Fin N) : (uniformFix i).toMeasure.IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure (⊤ : PositiveCompacts (↥(fixGroup i)))

theorem continuous_fixAction (i : Fin N) :
    Continuous fun p : ↥(fixGroup i) × SpinSpace N => spinAction p.1.val p.2 :=
  (continuous_spinAction_apply N).comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)

theorem spinAction_fix {i : Fin N} (g : ↥(fixGroup i)) :
    spinAction g.val (EuclideanSpace.single i 1) = EuclideanSpace.single i 1 :=
  g.property

theorem spinAction_coord {i : Fin N} (g : ↥(fixGroup i)) (x : SpinSpace N) :
    spinAction g.val x i = x i := by
  simpa only [spinAction_fix, EuclideanSpace.inner_single_left, map_one, one_mul] using
    (spinAction g.val).inner_map_map (EuclideanSpace.single i 1) x

theorem exists_fixGroup {i : Fin N} (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (hU : U (EuclideanSpace.single i 1) = EuclideanSpace.single i 1) :
    ∃ g : ↥(fixGroup i), spinAction g.val = U := by
  let g : SpinGroup N := (Unitary.linearIsometryEquiv.symm U)⁻¹
  have he : spinAction g = U := by simp [spinAction, g]
  have hg : g ∈ fixGroup i := by
    change spinAction g (EuclideanSpace.single i 1) = _
    rw [he, hU]
  exact ⟨⟨g, hg⟩, he⟩

def fixedAverage (i : Fin N) (F : SpinSpace N → ℝ) (x : SpinSpace N) : ℝ :=
  ∫ g : ↥(fixGroup i), F (spinAction g.val x) ∂(uniformFix i).toMeasure

theorem fixedAverage_apply (i : Fin N) (F : SpinSpace N → ℝ)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (hU : U (EuclideanSpace.single i 1) = EuclideanSpace.single i 1) (x : SpinSpace N) :
    fixedAverage i F (U x) = fixedAverage i F x := by
  obtain ⟨h, he⟩ := exists_fixGroup U hU
  have hmul (g : ↥(fixGroup i)) : spinAction (h * g).val x = spinAction g.val (U x) := by
    rw [Subgroup.coe_mul, spinAction_mul_apply, he]
  have hi := integral_mul_left_eq_self (μ := (uniformFix i).toMeasure)
    (fun g => F (spinAction g.val x)) h
  simp only [hmul] at hi
  exact hi

theorem continuous_fixedAverage (i : Fin N) {F : SpinSpace N → ℝ} (hF : Continuous F) :
    Continuous (fixedAverage i F) := by
  let f := fun x => fun g : ↥(fixGroup i) => F (spinAction g.val x)
  have hf : Continuous f.uncurry := hF.comp ((continuous_fixAction i).comp continuous_swap)
  change Continuous (fun x => ∫ g, f x g ∂(uniformFix i).toMeasure)
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
    (μ := (uniformFix i).toMeasure) hf isCompact_univ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
