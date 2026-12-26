module

public import ONModel3D.StatisticalMechanics.Cylinder.Count.Coordinate

/-! The occupation count for an open energy interval is a finite sum, with momentum filtered before restricting to the interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count

open Set Filter

variable {N d L : ℕ+} {β ρ c lead : ℝ} {R : Action N d} {p : Option Momentum}
variable {u v A M ε : ℝ}

theorem Series.counts_of_iff {ι : Type} {s : Series ι} {a b : ℝ} {P : ι → Prop} {n : ℕ}
    (he : ∀ i, s.x i ∈ Ioo a b ↔ P i) (h : HasSum (fun i : Subtype P => s.m i.val) n) :
    s.Counts a b n := by
  let e : {i : ι // s.x i ∈ Ioo a b} ≃ Subtype P := Equiv.subtypeEquivRight he
  exact e.hasSum_iff.mpr h

theorem model_nat_sum (R : Action N d) (p : Option Momentum) (u v : ℝ) :
    ∃ n : ℕ, HasSum (fun a : {a : Occupation // MatchesMomentum p a ∧ frequency a ∈ Ioo u v} =>
      multiplicity R a.val) n := by
  have hS : Set.Finite {a : Occupation | MatchesMomentum p a ∧ frequency a ∈ Ioo u v} :=
    (Energy.finite_le v).subset (fun _ h => h.2.2.le)
  let _ : Fintype {a : Occupation // MatchesMomentum p a ∧ frequency a ∈ Ioo u v} := hS.fintype
  exact ⟨_, hasSum_fintype _⟩

theorem model_counts {n : ℕ}
    (h : HasSum (fun a : {a : Occupation // MatchesMomentum p a ∧ frequency a ∈ Ioo u v} =>
      multiplicity R a.val) n) :
    (model R p).Counts (Real.exp (-v)) (Real.exp (-u)) n := by
  refine Series.counts_of_iff (s := model R p) (P := fun a => frequency a.val ∈ Ioo u v)
    (fun a => exp_window (x := frequency a.val) (u := u) (v := v)) ?_
  exact (Equiv.subtypeSubtypeEquivSubtypeInter (MatchesMomentum p)
    (fun a => frequency a ∈ Ioo u v)).hasSum_iff.mpr h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count
end
