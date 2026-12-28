module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Law

/-! # Dropping unobserved sign coordinates

An arbitrary real test of the old records factors through the first
projection. This gives the original entropy table for every state,
including states with deterministic exterior spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open UniqueCFT.Entropy

variable (ν : Channel.State) (X : ℝ) {A B : Finset Tag} {F : Finset Entry}

theorem integral_forget (hab : A ⊆ B) {f : Sample → ℝ} (hf : Measurable f)
    (he : ∀ p q, p.1 = q.1 → (∀ i ∈ A, p.2 i = q.2 i) → f p = f q) :
    (∫ p, f p ∂law ν X B) = ∫ p, f p ∂law ν X A := by
  have h (μ : Measure Sample) : (∫ p, f p ∂μ) = ∫ x, x ∂μ.map f :=
    (integral_map (f := fun x : ℝ => x) hf.aemeasurable
      measurable_id.aestronglyMeasurable).symm
  rw [h,map_forget ν X hab hf he,← h]

theorem uses_forget {f : Sample → ℝ} (hu : Uses same F f)
    (p q : Sample) (hp : p.1 = q.1) (hb : ∀ i ∈ F.toRight, p.2 i = q.2 i) :
    f p = f q := by
  apply hu
  rintro ((i | i) | j) hj
  · change p.1.1 i = q.1.1 i
    rw [hp]
  · change p.1.2 i = q.1.2 i
    rw [hp]
  · exact hb j (mem_toRight.mpr hj)

theorem values_eq (hb : F.toRight ⊆ B) :
    values same base (law ν X B) F = values same base (law ν X F.toRight) F := by
  ext r
  simp only [values,Set.mem_ofPred_eq,Test.value]
  exact exists_congr fun u => and_congr_right fun hu => by
    rw [integral_forget ν X hb u.meas (uses_forget hu)]

theorem cost_eq (hb : F.toRight ⊆ B) :
    cost same base (law ν X B) F = cost same base (law ν X F.toRight) F :=
  congrArg sSup (values_eq ν X hb)

private theorem old_value (u : Test White.Sample) :
    (u.pull Prod.fst measurable_fst).value base (law ν X A) =
      u.value White.base (White.law ν X) := by
  have pull {μ : Measure Sample} {ρ : Measure White.Sample}
      (h : MeasurePreserving Prod.fst μ ρ) {g : White.Sample → ℝ} (hg : Measurable g) :
      (∫ p, g p.1 ∂μ) = ∫ q, g q ∂ρ :=
    (integral_map (μ := μ) measurable_fst.aemeasurable
      hg.aestronglyMeasurable).symm.trans (by rw [h.map_eq])
  have hp : MeasurePreserving Prod.fst base White.base := measurePreserving_fst
  exact congrArg₂ (· - ·) (pull (marginal ν X A) u.meas)
    (congrArg Real.log (pull hp u.meas.exp))

theorem old_cost (D : Finset Label) (A : Finset Tag) :
    cost same base (law ν X A) (old D) = cost White.same White.base (White.law ν X) D := by
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨u,hu,rfl⟩
    let z : Tag → Relay.Bit := fun _ _ => false
    let v := u.pull (fun p => (p,z)) measurable_prodMk_right
    refine ⟨v,?_,?_⟩
    · intro p q h
      apply hu
      intro i hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      exact h k hk
    rw [← old_value (A := A) ν X v]
    have he : (v.pull (Prod.fst : Sample → White.Sample) measurable_fst).f = u.f := by
      funext p
      apply hu
      intro i hi
      obtain ⟨k,_,rfl⟩ := mem_image.mp hi
      cases k <;> rfl
    simp only [Test.value,Test.logMean,he]
  rintro ⟨u,hu,rfl⟩
  refine ⟨u.pull Prod.fst measurable_fst,?_,old_value ν X u⟩
  exact fun p q h => hu p.1 q.1 fun i hi => h _ (mem_old.mpr hi)

@[simp] theorem H_old (D : Finset Label) : H ν X (old D) = White.H ν X D := by
  rw [H,old_cost,White.H,old,sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
  rfl

@[simp] theorem cmi_old (P D Q : Finset Label) :
    cmi (H ν X) (old P) (old D) (old Q) = cmi (White.H ν X) P D Q := by
  simp only [cmi, ← old_union, H_old]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
