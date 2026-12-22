module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove.Update

/-! Group the negative legs by their original center and remove the positive source. Every listed occurrence contributes its own term in the free-state exchange. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove

open MeasureTheory Dipole Bridge.Arm StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Row
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {x y : ι → Site} {V : ι → ι → ℝ} {i j : ι} {U B : ℝ}

variable {p : ι → Label} {s t : Label} {u v : Site} {c d : ℝ}

variable {P : XY.Charge Site} {T : ι → List Site}

omit [Fintype ι] in
theorem pack (A : ι → XY.Charge Site) (T : ι → List Site)
    (h : ∀ j, ∃ L : List Site, A j = labels L / labels (T j)) (S : Finset ι) :
    ∃ L R : List Site, (∏ j ∈ S, A j) = labels L / labels R ∧
      ∀ f : Site → ℝ, legSum R f = ∑ j ∈ S, legSum (T j) f := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],[],by simp,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨L,R,he,hR⟩ := ih
    obtain ⟨J,hJ⟩ := h j
    refine ⟨J++L,T j++R,?_,fun f => ?_⟩
    · rw [Finset.prod_insert hj,hJ,he,Dipole.Label.labels_append,Dipole.Label.labels_append,div_mul_div_comm]
    · rw [Finset.sum_insert hj,← hR]
      simp [legSum]

def term (ν : ProbabilityMeasure (SpinConfiguration 2)) (Q P : XY.Charge Site)
    (u v : Site) := corr ν (Q * evaluation v / evaluation u) * leg ν P u v

theorem exchange (hν : IsFreeBoundaryState betaChi ν)
    (b a : ι → Site) (S : Finset ι) (i : ι) (u : Site)
    (h : ∀ j, ∃ L : List Site,
      Label.atom (x j) (y j) (p j) / (if j ∈ S then shortLeg b a j else 1) /
        (if i = j then evaluation u else 1) = labels L / labels (T j)) :
    corr ν (word x y p) * corr ν (background b a S) ≤
      ∑ j, legSum (T j) (term ν (word x y p) (background b a S) u) := by
  obtain ⟨L,R,he,hs⟩ := pack _ _ h Finset.univ
  have hb : (∏ j, if j ∈ S then shortLeg b a j else 1) = background b a S := by
    rw [← Finset.prod_filter]
    simp [background,shortLeg]
  rw [Finset.prod_div_distrib,Finset.prod_div_distrib,hb,Finset.prod_ite_eq,
    ite_eq_left (Finset.mem_univ _)] at he
  rw [← hs]
  refine corr_leg hν _ _ u L R ?_
  rw [mul_div_assoc,← he, mul_div_cancel]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove
end
