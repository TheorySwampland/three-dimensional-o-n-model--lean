module

public import ONModel3D.StatisticalMechanics.LeeYang.Interaction
public import ONModel3D.StatisticalMechanics.FiniteVolume

/-! Send the free boundary to infinity for a fixed nonnegative site
profile of finite support. A single increasing family of free cubes works
for the whole moment sequence in the product topology. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.LeeYang
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- With zero exterior vectors, only bonds having both endpoints in the
volume contribute. Each such bond preserves the Lee–Yang approximation. -/
theorem admits_free (i : Fin N) (hβ : 0 ≤ β) (Λ : Finset Site) :
    Admits i (fun η : Pattern N Λ => β * ∑ e ∈ incidentBonds Λ,
      ⟪field Λ 0 η e.1, field Λ 0 η (e.1 + Pi.single e.2 1)⟫_ℝ) := by
  induction incidentBonds Λ using Finset.induction_on with
  | empty =>
    have hz : linearField i (fun _ : ↥Λ => fun _ => 0) = fun _ => 0 := by
      funext η
      simp [linearField]
    simpa [hz] using admits_field i (fun _ : ↥Λ => fun _ => 0)
  | @insert e S he ih =>
    by_cases hx : e.1 ∈ Λ
    · by_cases hy : e.1 + Pi.single e.2 1 ∈ Λ
      · convert ih.edge ⟨_,hx⟩ ⟨_,hy⟩ hβ using 1
        funext η
        simp only [Finset.sum_insert he, mul_add, field, dite_eq_left hx, dite_eq_left hy]
        exact add_comm _ _
      · simpa [Finset.sum_insert he, field, hy] using ih
    · simpa [Finset.sum_insert he, field, hx] using ih

private theorem projection_extend {S Λ : Finset Site} (h : S ⊆ Λ)
    (c : Site → ℝ) (i : Fin N) (η : Pattern N Λ) :
    projection (fun x : ↥S => c x.val) i (fun x => η ⟨x.val,h x.property⟩) =
      projection (fun x : ↥Λ => if x.val ∈ S then c x.val else 0) i η := by
  simp only [projection, ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ => ⟨x.val,h x.property⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩
  · exact fun _ _ _ _ he => Subtype.ext (congrArg (fun x : ↥Λ => x.val) he)
  · exact fun x hx => ⟨⟨x.val,(Finset.mem_filter.mp hx).2⟩,Finset.mem_univ _,rfl⟩

/-- Every closed condition on all single-component moments which holds
for admissible finite systems holds in the specified free state. -/
theorem free_of_admits (i : Fin N) (P : (ℕ → ℝ) → Prop) (hclosed : IsClosed {m | P m})
    (hfinite : ∀ {I : Type} [Fintype I] [Nonempty I] {H : (I → Spin N) → ℝ},
      Admits i H → ∀ {c : I → ℝ}, (∀ x, 0 ≤ c x) →
        P (fun n => mean H (fun σ => projection c i σ ^ n)))
    (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (S : Finset Site) {c : Site → ℝ} (hc : ∀ x ∈ S, 0 ≤ c x) :
    P (fun n => ∫ σ, (∑ x ∈ S, c x * (σ x).val i) ^ n ∂ν.toMeasure) := by
  let X := projection (fun x : ↥S => c x.val) i
  let F (n : ℕ) : C(Pattern N S, ℝ) :=
    ⟨fun η => X η ^ n, (continuous_projection _ i).pow n⟩
  have hX (σ : SpinConfiguration N) :
      X (fun x => σ x.val) = ∑ x ∈ S, c x * (σ x).val i :=
    Finset.sum_coe_sort S (fun x => c x * (σ x).val i)
  have ht : Tendsto (fun r n => freeExpectation β r S (F n)) atTop
      (𝓝 (fun n => ∫ σ, (∑ x ∈ S, c x * (σ x).val i) ^ n ∂ν.toMeasure)) := by
    refine tendsto_pi_nhds.mpr fun n => ?_
    simpa only [F, ContinuousMap.coe_mk, hX] using hν S (F n)
  apply hclosed.mem_of_tendsto ht
  filter_upwards [eventually_subset_box S] with r hr
  let _ : Nonempty ↥(box r) := ⟨⟨0, by simp [box, Fintype.mem_piFinset]⟩⟩
  have hd (x : ↥(box r)) : 0 ≤ if x.val ∈ S then c x.val else 0 := by
    split
    · exact hc _ ‹_›
    · exact le_rfl
  change P (fun n => freeExpectation β r S (F n))
  simp only [freeExpectation, dite_eq_left hr, F, ContinuousMap.coe_mk, X,
    projection_extend hr c i]
  exact hfinite (admits_free i hβ (box r)) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang
end
