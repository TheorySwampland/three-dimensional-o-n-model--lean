module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove.Source

/-! Exact leg exchanges in the two stages of label removal. For a double source the auxiliary site of an already paired negative double is absent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove

open MeasureTheory Dipole Bridge.Arm StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Row
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {x y : ι → Site} {V : ι → ι → ℝ} {i j : ι} {U B : ℝ}

variable {p : ι → Label} {s t : Label} {u v : Site} {c d : ℝ}

open scoped Classical

def receiver (x y : ι → Site) (p : ι → Label) (i j : ι) :=
  if i = j then [] else Label.target (x j) (y j) (p j)

theorem heavy_exchange (hν : IsFreeBoundaryState betaChi ν)
    (hi : (p i).Heavy) :
    corr ν (word x y p) * corr ν (pads x y p i) ≤
      ∑ j, legSum (receiver x y p i j) (term ν (word x y p) (pads x y p i) (x i)) := by
  refine exchange (T := receiver x y p i) hν _ _ _ i _ ?_
  intro j
  by_cases he : i = j
  · subst j
    simp only [receiver,ite_true,mem_loaded,true_or,shortLeg,source,labels_nil,div_one]
    exact Label.from_heavy hi _ _
  have hm : j ∈ loaded p i ↔ (p j).flip.Heavy := by rw [mem_loaded,or_iff_right (Ne.symm he)]
  simp only [receiver,ite_eq_right he,hm,shortLeg,source,div_one]
  exact Label.residual ..

theorem light_exchange (hν : IsFreeBoundaryState betaChi ν)
    (ho : ∀ j, (p j).Ordinary) (hi : (p i).Light) :
    corr ν (word x y p) ≤ ∑ j, legSum (Label.minus (x j) (y j) (p j))
      (term ν (word x y p) 1 (Label.plus (x i) (y i) (p i))) := by
  have hh : ∀ j, ∃ L : List Site,
      Label.atom (x j) (y j) (p j) / (if j ∈ (∅ : Finset ι) then shortLeg x y j else 1) /
        (if i = j then evaluation (Label.plus (x i) (y i) (p i)) else 1) =
          labels L / labels (Label.minus (x j) (y j) (p j)) := by
    intro j
    simp only [Finset.notMem_empty,ite_false,div_one]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact ⟨[],Label.from_light hi _ _⟩
    rw [ite_eq_right he,div_one]
    exact Label.other (ho j) _ _
  simpa only [background,Finset.prod_empty,corr_one,mul_one] using
    exchange (T := fun j => Label.minus (x j) (y j) (p j)) hν x y ∅ i _ hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove
end
