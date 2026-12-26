module

public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Definition
import Mathlib.Tactic

/-! Integrating concatenated vectors of independent identically
distributed coordinates. Reversal preserves the same product law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab

open Filter MeasureTheory Stationary
open FixedCenter.Large
open scoped Topology ComplexConjugate InnerProductSpace


variable {X : Type} [TopologicalSpace X] {m n : ℕ}

theorem continuous_append :
    Continuous (fun p : (Fin m → X) × (Fin n → X) => Fin.append p.1 p.2) := by
  refine continuous_pi fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]
    exact (continuous_apply i).comp continuous_fst
  simp only [Fin.append_right]
  exact (continuous_apply i).comp continuous_snd

variable [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

omit [TopologicalSpace X] in
theorem integral_rev (F : (Fin m → X) → ℝ) :
    (∫ s, F s ∂Measure.pi (fun _ => μ)) =
      ∫ s : Fin m → X, F (fun i => s i.rev) ∂Measure.pi (fun _ => μ) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m => X) Fin.revPerm
  have he : MeasurePreserving e (Measure.pi (fun _ => μ)) (Measure.pi (fun _ => μ)) :=
    measurePreserving_piCongrLeft (fun _ : Fin m => μ) Fin.revPerm
  exact (he.symm.integral_comp' F).symm

variable [CompactSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem integral_append {F : (Fin (m+n) → X) → ℝ} (hF : Continuous F) :
    (∫ s, F s ∂Measure.pi (fun _ => μ)) =
      ∫ a : Fin m → X, ∫ b : Fin n → X, F (Fin.append a b) ∂Measure.pi (fun _ => μ)
        ∂Measure.pi (fun _ => μ) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (m+n) => X) finSumFinEquiv
  let f := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => X)
  have ha := measurePreserving_piCongrLeft (fun _ : Fin (m+n) => μ) finSumFinEquiv
  have hb := (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => μ)).symm
  have he (p : (Fin m → X) × (Fin n → X)) : e (f.symm p) = Fin.append p.1 p.2 := by
    funext i
    obtain ⟨j,rfl⟩ := (@finSumFinEquiv m n).surjective i
    rw [show e (f.symm p) = Equiv.piCongrLeft (fun _ : Fin (m+n) => X)
      finSumFinEquiv (f.symm p) from rfl, Equiv.piCongrLeft_apply_apply]
    cases j with
    | inl j => exact (Fin.append_left p.1 p.2 j).symm
    | inr j => exact (Fin.append_right p.1 p.2 j).symm
  rw [← ha.integral_comp' F]
  refine (hb.integral_comp' (fun a => F (e a))).symm.trans ?_
  have hc := hF.comp (continuous_append (m := m) (n := n))
  refine Eq.trans ?_ (integral_prod (fun p => F (Fin.append p.1 p.2))
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)))
  exact integral_congr_ae (ae_of_all _ fun p => congrArg F (he p))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab
end
