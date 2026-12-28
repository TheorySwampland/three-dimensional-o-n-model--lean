module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Record.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Identify a conditional expectation by summing the means on its finitely many atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Record

open Critical MeasureTheory

variable (μ : FieldLaw 2) (b : ℕ → Cut) (j : ℕ) {Y : Field 2 → ℝ}

/-- On the finite record the conditional expectation agrees almost
everywhere with the explicit average on the observed atom. -/
theorem conditional (hm : Measurable Y) (hY : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) :
    (fun ω => mean μ b j Y (Cell.read b j ω)) =ᵐ[μ.toMeasure]
      μ.toMeasure[Y | filtration b j] := by
  let R := fun ω => mean μ b j Y (Cell.read b j ω)
  have hR : Measurable[filtration b j] R :=
    (measurable_of_finite (mean μ b j Y)).comp (comap_measurable _)
  have hY' : Integrable Y μ.toMeasure :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω =>
      (Real.norm_of_nonneg (hY ω).1).trans_le (hY ω).2)
  have hR' : Integrable R μ.toMeasure :=
    Integrable.of_bound (hR.mono ((filtration b).le j) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        have hr := mean_mem μ b j hY (Cell.read b j ω)
        exact (Real.norm_of_nonneg hr.1).trans_le hr.2)
  refine ae_eq_condExp_of_forall_setIntegral_eq ((filtration b).le j) hY'
    (fun _ _ _ => hR'.integrableOn) ?_ hR.stronglyMeasurable.aestronglyMeasurable
  rintro _ ⟨s, _, rfl⟩ _
  classical
  let D (r : ↥s) := {ω | Cell.read b j ω = r.val}
  have hmD (r : ↥s) : MeasurableSet (D r) :=
    (Cell.measurable_read b j) (measurableSet_singleton r.val)
  have hd : Pairwise (Function.onFun Disjoint D) :=
    fun _ _ hne => Set.disjoint_left.mpr fun _ h₁ h₂ =>
      hne (Subtype.ext (Eq.trans (Eq.symm h₁) h₂))
  have hs : Cell.read b j ⁻¹' s = ⋃ r : ↥s, D r := by
    ext ω
    exact ⟨fun h => Set.mem_iUnion.mpr ⟨⟨Cell.read b j ω,h⟩,rfl⟩, fun h => by
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp h
      change Cell.read b j ω ∈ s
      exact (show Cell.read b j ω = r.val from hr).symm ▸ r.property⟩
  rw [hs, integral_iUnion_fintype hmD hd (fun _ => hR'.integrableOn),
    integral_iUnion_fintype hmD hd (fun _ => hY'.integrableOn)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have he : Set.EqOn R (fun _ => mean μ b j Y r.val) (D r) :=
    fun _ h => congrArg (mean μ b j Y) h
  rw [setIntegral_congr_fun (hmD r) he, setIntegral_const, smul_eq_mul]
  exact mean_mass μ b j Y r.val

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Record
end
