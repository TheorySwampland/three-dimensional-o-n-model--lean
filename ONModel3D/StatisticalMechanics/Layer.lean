module

public import ONModel3D.StatisticalMechanics.Recovery

/-! Two neighboring coordinate layers determine a full zero-field Gibbs
law at any strictly positive inverse temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {x : Site} {k : Fin 3} {a b : ℤ}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def layers (k : Fin 3) (a b : ℤ) : Set Site := {z | a ≤ z k ∧ z k ≤ b}

private theorem level_step (y : Site) (k i : Fin 3) :
    (y + (Pi.single i 1 : Site)) k = y k + if i = k then 1 else 0 := by
  by_cases h : i = k
  · simp [h]
  · simp [h,Ne.symm h]

private theorem predecessor_level (e : Site × Fin 3) (k : Fin 3) :
    target e k = e.1 k + if e.2 = k then 1 else 0 := level_step _ _ _

theorem upper_exterior_bond (hab : a < b) (hx : x k = b + 1) :
    ∃ y e, SingleExteriorBond (layers k a b) y x e := by
  let y := x - Pi.single k 1
  have hy : y k = b := by simp [y,hx]
  refine ⟨y,(y,k),⟨by simp [layers,hy,hab.le],fun h => by rw [h,hy] at hx; omega,
    .inl ⟨rfl,sub_add_cancel _ _⟩,?_⟩⟩
  intro e he hn
  have hd := predecessor_level e k
  simp only [mem_incident,Finset.mem_singleton] at he
  simp only [layers,Set.mem_ofPred_eq]
  rcases he with he | he
  · have hi : e.2 ≠ k := fun h => hn (Prod.ext he h)
    rw [ite_eq_right hi,he,hy] at hd
    rw [he,hy]
    omega
  · rw [he,hy] at hd ⊢
    split at hd <;> omega

theorem lower_exterior_bond (hab : a < b) (hx : x k = a - 1) :
    ∃ y e, SingleExteriorBond (layers k a b) y x e := by
  let y := x + Pi.single k 1
  have hy : y k = a := by simp [y,hx]
  refine ⟨y,(x,k),⟨by simp [layers,hy,hab.le],fun h => by rw [h,hy] at hx; omega,
    .inr ⟨rfl,rfl⟩,?_⟩⟩
  intro e he hn
  have hd := predecessor_level e k
  simp only [mem_incident,Finset.mem_singleton] at he
  simp only [layers,Set.mem_ofPred_eq]
  rcases he with he | he
  · rw [he,hy] at hd ⊢
    split at hd <;> omega
  · have hi : e.2 ≠ k := by
      intro hi
      apply hn
      refine Prod.ext ?_ hi
      unfold target at he
      rw [hi] at he
      exact add_right_cancel he
    rw [ite_eq_right hi,he,hy] at hd
    rw [he,hy]
    omega

theorem recover_layers (hβ : 0 < β) (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (hab : a < b) (h : AgreesOn μ.toMeasure ν.toMeasure (layers k a b)) :
    AgreesOn μ.toMeasure ν.toMeasure (layers k (a-1) (b+1)) := by
  apply recover_region hβ hμ hν h
  intro z hz hn
  simp only [layers,Set.mem_ofPred_eq] at hz hn
  by_cases he : z k = b + 1
  · exact upper_exterior_bond hab he
  · exact lower_exterior_bond hab (by omega)

theorem eq_of_agreesOn_layers (hβ : 0 < β) (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (hab : a < b) (h : AgreesOn μ.toMeasure ν.toMeasure (layers k a b)) : μ = ν := by
  have he (n : ℕ) : AgreesOn μ.toMeasure ν.toMeasure (layers k (a-n) (b+n)) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [Nat.cast_succ,← sub_sub,← add_assoc]
      exact recover_layers hβ hμ hν (by omega) ih
  apply ProbabilityMeasure.toMeasure_injective
  apply AgreesOn.eq
  apply agreesOn_of_exhaustion (l := atTop) he
  intro z _
  filter_upwards [eventually_ge_atTop ((a-z k).natAbs + (z k-b).natAbs)] with n hn
  simp only [layers,Set.mem_ofPred_eq]
  omega

/-- No translation invariance or internal symmetry is assumed. -/
theorem eq_of_two_layers (hβ : 0 < β) (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (k : Fin 3) (a : ℤ)
    (h : ∀ S : Finset Site, (S : Set Site) ⊆ layers k a (a+1) → ∀ F : C(Pattern N S,ℝ),
      (∫ σ, observe F σ ∂μ.toMeasure) = ∫ σ, observe F σ ∂ν.toMeasure) : μ = ν :=
  eq_of_agreesOn_layers hβ hμ hν (lt_add_one a) (agreesOn_iff_observe.mpr h)

end QFTModel.ONModel3D.StatisticalMechanics
end
