module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Record

/-! The zeroth and first moments after summing all old roots at a
single marked site. The relative displacement is kept inside the
Palm expectation, so a joint cancellation survives the reindexing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory


section Moment

variable {Ξ : Type*} [MeasurableSpace Ξ] {π : Measure Ξ} {X : Ξ → Site → Observable} {r : ℕ}

/-- An array of Palm readings with its intensity restored. -/
def restore (π : Measure Ξ) (ρ : ℝ) (X : Ξ → Site → Observable) : Site → Observable :=
  fun u => ρ • mean π (fun ξ => X ξ u)

theorem total_restore (ρ : ℝ)
    (hi : ∀ u ∈ box r, ∀ σ, Integrable (fun ξ => X ξ u σ) π) :
    total r (restore π ρ X) = ρ • mean π (fun ξ => total r (X ξ)) := by
  funext σ
  simp only [total, restore, mean, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [integral_finsetSum _ (fun _ hu => hi _ hu σ), Finset.mul_sum]

theorem first_restore (ρ : ℝ)
    (hi : ∀ u ∈ box r, ∀ σ, Integrable (fun ξ => X ξ u σ) π) (j : Fin 3) :
    first r (restore π ρ X) j = ρ • mean π (fun ξ => first r (X ξ) j) := by
  funext σ
  simp only [first, restore, mean, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [integral_finsetSum _ (fun u hu => (hi u hu σ).const_mul (u j : ℝ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_const_mul, mul_left_comm]

theorem total_sub (r : ℕ) (W V : Site → Observable) :
    total r (W - V) = total r W - total r V := by
  simp only [total, Pi.sub_apply, Finset.sum_sub_distrib]

theorem first_sub (r : ℕ) (W V : Site → Observable) (i : Fin 3) :
    first r (W - V) i = first r W i - first r V i := by
  simp only [first, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

end Moment

variable {Ω I K Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K]
    {μ : Measure Ω} [SFinite μ] {π : ProbabilityMeasure Ξ} {ρ : ℝ}
    {record : Ω × K → Ξ} {X : Ξ → Site → Observable} {r : ℕ}

theorem Stage.palm {A : Stage Ω I K}
    (h : Palm μ (fun ω => A.marks ω 0) ρ π record)
    (hi : ∀ u ∈ box r, ∀ σ, Integrable (fun ξ => X ξ u σ) π.toMeasure)
    (he : ∀ u ∈ box r, ∀ᵐ ω ∂μ, ∀ k ∈ A.marks ω 0,
      ∑ i ∈ A.roots ω (-u), A.change ω i k = X (record (ω,k)) u) :
    A.Finite μ r ∧ ∀ u ∈ box r, A.values μ u = restore π.toMeasure ρ X u := by
  have ha (u : Site) (hu : u ∈ box r) :=
    h.values_eq (A := A) (u := u) (X := fun ξ => X ξ u) (hi u hu) (he u hu)
  exact ⟨fun u hu => (ha u hu).1,fun u hu => (ha u hu).2⟩

/-- Single-stage insertion with the cell intensity outside the Palm integral. -/
theorem Update.palm [DecidableEq K] {U : Update Ω I K}
    (ho : ∀ᵐ ω ∂μ, U.Ordered r ω) (hs : U.stage.Stationary μ r)
    (hi : ∀ σ, Integrable (fun ω => U.initial ω σ) μ)
    (h : Palm μ (fun ω => U.marks ω 0) ρ π record)
    (hf : ∀ u ∈ box r, ∀ σ, Integrable (fun ξ => X ξ u σ) π.toMeasure)
    (he : ∀ u ∈ box r, ∀ᵐ ω ∂μ, ∀ k ∈ U.marks ω 0,
      ∑ i ∈ U.roots ω (-u), U.stage.change ω i k = X (record (ω,k)) u) :
    mean μ U.final - mean μ U.initial = shiftSum r (restore π.toMeasure ρ X) := by
  obtain ⟨hfin,heq⟩ := Stage.palm (A := U.stage) h hf he
  rw [Update.Regular.telescope (U := U) (μ := μ) (r := r) ⟨ho,hs,hfin,hi⟩]
  exact Finset.sum_congr rfl fun u hu => by rw [heq u hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
