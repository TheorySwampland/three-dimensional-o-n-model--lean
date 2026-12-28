module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Local

/-! Actual component labels of the restricted two-colour graph. Adding
the rest of the sampled bonds can only merge labels. In the common
bond experiment, opposite signs never merge in their own colour. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Gap
open XY.Current (internal_mono)

variable {A D : Finset Site} {i : Fin 2} {ω : Sample} {x y : Site}

def component (w : Arm.BondState A) (i : Fin 2) : Setoid Site :=
  ⟨Arm.connected w i, Relation.EqvGen.equivalence _⟩

def labels (A : Finset Site) (ω : Sample) : Colour.Cluster :=
  fun i x => (Quotient.mk (component (restrict A ω) i) x).out

theorem label_eq :
    labels A ω i x = labels A ω i y ↔ Arm.connected (restrict A ω) i x y :=
  Quotient.out_inj.trans Quotient.eq

theorem connected_mono (h : A ⊆ D) (hxy : labels A ω i x = labels A ω i y) :
    labels D ω i x = labels D ω i y := by
  rw [label_eq] at hxy ⊢
  refine Relation.EqvGen.mono ?_ x y hxy
  rintro u v ⟨e, he, hx, hy⟩
  exact ⟨⟨e.val, internal_mono h e.property⟩, he, hx, hy⟩

theorem measurable_labels (A : Finset Site) (i : Fin 2) (x : Site) :
    Measurable (fun ω => labels A ω i x) :=
  (measurable_of_countable (fun w : Arm.BondState A =>
    (Quotient.mk (component w i) x).out)).comp (measurable_restrict A)

/-- Open edges preserve the sign throughout either colour component. -/
theorem compatible (A : Finset Site)
    (h : ∀ i e, ω.2 i e = true → 0 < (ω.1 e.1).val i * (ω.1 (target e)).val i) :
    Colour.Compatible (labels A ω) ω.1 := by
  intro j x y he
  have hs : 0 < (ω.1 x).val j ↔ 0 < (ω.1 y).val j := by
    rw [label_eq] at he
    induction he with
    | rel u v huv =>
      obtain ⟨e, he, rfl, rfl⟩ := huv
      rcases mul_pos_iff.mp (h j e.val he) with hpos | hneg
      · exact iff_of_true hpos.1 hpos.2
      · exact iff_of_false hneg.1.not_gt hneg.2.not_gt
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ hab hbc => exact hab.trans hbc
  by_cases hx : 0 < (ω.1 x).val j
  · exact (mul_pos hx (hs.mp hx)).le
  · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hx) (le_of_not_gt (mt hs.mpr hx))

theorem ae_sign (J : LatticeBond → ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) :
    ∀ᵐ ω ∂(law J μ).toMeasure, ∀ i e, ω.2 i e = true →
      0 < (ω.1 e.1).val i * (ω.1 (target e)).val i := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun e => ?_
  let E : Set Sample := {ω | ω.2 i e = true →
    0 < (ω.1 e.1).val i * (ω.1 (target e)).val i}
  have hm : MeasurableSet E := by
    have h₁ : Measurable (fun ω : Sample => ω.2 i e) :=
      (measurable_pi_apply e).comp ((measurable_pi_apply i).comp measurable_snd)
    have h₂ : Continuous (fun σ : SpinConfiguration 2 =>
        (σ e.1).val i * (σ (target e)).val i) := by fun_prop
    exact (measurableSet_eq_fun h₁ measurable_const).imp
      (measurableSet_lt measurable_const (h₂.measurable.comp measurable_fst))
  change ∀ᵐ ω ∂μ.toMeasure.bind (kernel J), ω ∈ E
  rw [ae_iff]
  change μ.toMeasure.bind (kernel J) Eᶜ = 0
  rw [Measure.bind_apply hm.compl (kernel J).aemeasurable]
  refine (lintegral_eq_zero_iff ((kernel J).measurable_coe hm.compl)).mpr
    (.of_forall fun σ => ?_)
  change kernel J σ Eᶜ = 0
  rw [kernel_apply J σ hm.compl,
    show sample J σ ⁻¹' Eᶜ = ∅ from Set.eq_empty_iff_forall_notMem.mpr
      (fun u hn => hn (same_sign J σ u i e)), measure_empty]

theorem ae_compatible (J : LatticeBond → ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) :
    ∀ᵐ ω ∂(law J μ).toMeasure, ∀ A, Colour.Compatible (labels A ω) ω.1 :=
  (ae_sign J μ).mono fun _ h A => compatible A h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond
end
