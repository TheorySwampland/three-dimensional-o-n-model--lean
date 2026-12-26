module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Law
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Project away two unused axes. The four selected coordinates are then among
those of a uniform point of the transverse ball. This gives the small-radius
bounds of `centerstep/slope.md` without computing the full beta density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open MeasureTheory PhaseDiagram Metric
open Moderate.Coupling (Distinct both)
open QuantumFieldTheory.SpinField.Critical.Charge (Residual Transverse spinProj
  spinProj_preserving spinProj_apply)
open Decay.Duration.Cut (disc_map scale)

variable {N : ℕ+} {a b c d : Fin N} {ι : Type}

/-- Sum of the selected squared coordinates of a point in the transverse ball. -/
def selected (S : Finset ι) (x : EuclideanSpace ℝ ι) := ∑ i ∈ S, (x i) ^ 2

theorem continuous_selected (S : Finset ι) : Continuous (selected S) :=
  continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 _ i).pow _

theorem exists_projection (hN : 6 ≤ N.val) (h : Distinct a b c d) :
    ∃ (e f : Fin N) (S : Finset (Residual e f)), e ≠ f ∧ S.card = 4 ∧
      ∀ σ : Spin N, selected S (spinProj e f σ).val = both a b c d σ := by
  let T : Finset (Fin N) := {a,b,c,d}
  have ht : T.card = 4 := by
    simp [T, h.ab, h.ac, h.ad, h.bc, h.bd, h.cd]
  have hh : 1 < Tᶜ.card := by
    rw [Finset.card_compl, ht, Fintype.card_fin]
    omega
  obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp hh
  have ho (x : Fin N) (hx : x ∈ T) : x ≠ e ∧ x ≠ f :=
    ⟨fun h => (Finset.mem_compl.mp he) (h ▸ hx), fun h => (Finset.mem_compl.mp hf) (h ▸ hx)⟩
  let i : Residual e f := ⟨a,ho a (by simp [T])⟩
  let j : Residual e f := ⟨b,ho b (by simp [T])⟩
  let k : Residual e f := ⟨c,ho c (by simp [T])⟩
  let l : Residual e f := ⟨d,ho d (by simp [T])⟩
  have hij : i ≠ j := fun he => h.ab (congrArg Subtype.val he)
  have hik : i ≠ k := fun he => h.ac (congrArg Subtype.val he)
  have hil : i ≠ l := fun he => h.ad (congrArg Subtype.val he)
  have hjk : j ≠ k := fun he => h.bc (congrArg Subtype.val he)
  have hjl : j ≠ l := fun he => h.bd (congrArg Subtype.val he)
  have hkl : k ≠ l := fun he => h.cd (congrArg Subtype.val he)
  refine ⟨e, f, {i,j,k,l}, hef, by simp [hij, hik, hil, hjk, hjl, hkl], fun σ => ?_⟩
  simp only [selected, Finset.sum_insert (by simp [hij, hik, hil] :
    i ∉ ({j,k,l} : Finset (Residual e f))), Finset.sum_insert (by simp [hjk,hjl] :
    j ∉ ({k,l} : Finset (Residual e f))), Finset.sum_pair hkl, spinProj_apply]
  exact (add_assoc _ _ _).symm

theorem measure_projection {e f : Fin N} (hef : e ≠ f) {S : Finset (Residual e f)}
    (hs : ∀ σ : Spin N, selected S (spinProj e f σ).val = both a b c d σ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (sphereLaw N).real (both a b c d ⁻¹' A) = (scale e f).toReal *
      volume.real ((selected S ⁻¹' A) ∩ closedBall 0 1) := by
  have hm := hA.preimage (continuous_selected S).measurable
  have he : both a b c d ⁻¹' A = spinProj e f ⁻¹' (Subtype.val ⁻¹' (selected S ⁻¹' A)) := by
    ext σ
    simp only [Set.mem_preimage, hs]
  rw [he, (spinProj_preserving hef).measureReal_preimage
    ((hm.preimage measurable_subtypeVal).nullMeasurableSet), measureReal_def,
    ← Measure.map_apply measurable_subtypeVal hm, disc_map, smul_apply,
    Measure.restrict_apply hm, smul_eq_mul, ENNReal.toReal_mul, measureReal_def]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
