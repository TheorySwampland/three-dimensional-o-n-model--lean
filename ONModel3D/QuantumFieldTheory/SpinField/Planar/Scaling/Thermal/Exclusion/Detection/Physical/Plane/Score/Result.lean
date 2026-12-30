module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score.Project

/-! Two one-way comparisons of an insertion and one vacuum
density approximation suffice for magnetic detection on the
annulus. The remote angular report is eliminated before taking
any continuum limit of the insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score

open Filter MeasureTheory Critical Uniqueness
open Wall (Pair vacuum rim)
open Wall.Separation (fieldMeasure Decision Annulus Clear)
open Wall.Separation.Patch
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {Q : FieldLaw 2} {h : Realizes ν S p u Q} {t : ℝ}
    {ι I : Type*} {l : Filter ι} {j : ι → ℕ} {g : Sheet h l j t I}
    {L B D H J T R : ι → Set Site} {ρ η : ι → Measure (SpinConfiguration 2)}
    {X Y Z : ι → Reading} {ε a b : ℝ}

variable {α : Type} [Fintype α]

theorem both_sum [∀ i, IsFiniteMeasure (η i)] (hS : IsRawField S)
    {U : α → ι → Reading} (hu : ∀ d i, Valid (U d i))
    (hv : ∀ d, Both h l j t η (U d)) (ht : ∀ i σ, ∑ d, U d i σ ≤ 1)
    (s : Finset α) : Both h l j t η (fun i σ => ∑ d ∈ s, U d i σ) := by
  have valid (s : Finset α) (i : ι) : Valid (fun σ => ∑ d ∈ s, U d i σ) := by
    refine ⟨Finset.measurable_fun_sum _ (fun d _ => (hu d i).1),fun σ => ?_⟩
    exact ⟨Finset.sum_nonneg (fun d _ => ((hu d i).2 σ).1),
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun d _ _ => ((hu d i).2 σ).1)).trans (ht i σ)⟩
  induction s using Finset.induction_on with
  | empty =>
    let F : Decision (Annulus t) := ⟨0,Fin.elim0,0,fun _ => ⟨le_rfl,zero_le_one⟩⟩
    intro ε hε
    refine ⟨F,.of_forall fun i => ?_⟩
    have he : F.lattice h (j i) = (fun _ => 0) := rfl
    simp [he,loss,hε]
  | @insert d s hd ih =>
    have he : (fun i σ => ∑ e ∈ insert d s, U e i σ) =
        fun i => plus.value (U d i) (fun σ => ∑ e ∈ s, U e i σ) := by
      funext i σ
      obtain ⟨h₁,h₂⟩ := (valid (insert d s) i).2 σ
      dsimp only at h₁ h₂
      rw [Finset.sum_insert hd] at h₁ h₂ ⊢
      exact (show max (0:ℝ) (min 1 _) = _ from
        (congrArg (max 0) (min_eq_right h₂)).trans (max_eq_right h₁)).symm
    rw [he]
    exact plus.combine hS (hv d) ih (hu d) (valid s)

theorem both_fresh [∀ i, IsFiniteMeasure (η i)] (hS : IsRawField S)
    (hg : g.On L) (ha : 0 < a) (hb : 0 < b)
    (hl : ∀ᶠ i in l, L i ⊆ D i)
    (hf : Recovers h l j t L D) (hr : Recovers h l j t J R)
    (ht : Recovers h l j t T T)
    (hd : Dominates l D (fun _ => vacuum) η)
    (hq : Dominates l T (fun _ => vacuum) η)
    {F : α → Decision I} (hp : ∀ i, Partition (fun d => g.score (F d) i)) :
    Both h l j t η (fresh a b T J (fun i d => g.score (F d) i)) := by
  let U := fun d => g.score (F d)
  let V := fun d i => weight a b (T i) (J i) (U d i)
  have hu (d i) : Valid (U d i) := (hp i).valid d
  have hv (d i) : Valid (V d i) := weight_valid _ _ _ _ (hu d i)
  have hm (d) : Both h l j t η (U d) :=
    both hS (hu d) (supported hS (hu d) (g.strong _) hf (hg.decision _))
      (((hg.decision (F d)).and hl).mono fun _ hi => hi.1.mono hi.2) hd
  have hn (d) : Both h l j t η (V d) :=
    both_weight hS ha hb (hu d) (g.strong _) hr ht hq
  exact both_sum (U := fun d i σ => U d i σ * V d i σ) hS
    (fun d i => (hu d i).mul (hv d i))
    (fun d => times.combine hS (hm d) (hn d) (hu d) (hv d))
    (fun i σ => (((hp i).pair_valid (fun d => hv d i)).2 σ).2) Finset.univ

private theorem integral_cost {U V : Reading} (hu : Valid U) (hv : Valid V)
    (μ : Measure (SpinConfiguration 2)) [IsFiniteMeasure μ] :
    (∫ σ, V σ ∂μ) ≤ (∫ σ, U σ ∂μ) + loss μ U V ∧
    (∫ σ, 1 - V σ ∂μ) ≤ (∫ σ, 1 - U σ ∂μ) + loss μ U V := by
  rw [loss,← integral_add (hu.int μ) ((hu.gap hv).int μ),
    ← integral_add (hu.complement.int μ) ((hu.gap hv).int μ)]
  constructor
  · refine integral_mono (hv.int μ) ((hu.int μ).add ((hu.gap hv).int μ)) fun σ => ?_
    dsimp only [Pi.add_apply]
    linarith only [neg_le_abs (U σ - V σ)]
  refine integral_mono (hv.complement.int μ)
    ((hu.complement.int μ).add ((hu.gap hv).int μ)) fun σ => ?_
  dsimp only [Pi.add_apply]
  linarith only [le_abs_self (U σ - V σ)]

variable {O A : ι → Set Site} {P : ι → Pair}

theorem clear_of_score (hS : IsRawField S) (hg : g.On L)
    [∀ i, IsProbabilityMeasure (ρ i)]
    (hs : Separated l D (fun i => (fieldMeasure (P i)).toMeasure))
    (hm : StepDensity h l j g B D ρ (fun _ => vacuum))
    (hd : Dominates l D ρ (fun i => (fieldMeasure (P i)).toMeasure))
    (he : ∀ᶠ i in l, B i ⊆ T i ∧ T i ⊆ H i ∧ L i ∩ H i ⊆ J i ∧ L i ⊆ O i ∧ T i ⊆ O i)
    (hq : Dominates l O (fun i => replaced (H i) (J i))
      (fun i => (fieldMeasure (P i)).toMeasure))
    (hl : ∀ᶠ i in l, L i ⊆ A i) (hf : Recovers h l j t L A)
    (hr : Recovers h l j t J R) (ht : Recovers h l j t T T)
    (hu : Dominates l A (fun _ => vacuum) (fun i => (fieldMeasure (P i)).toMeasure)) :
    Clear h l j P t := by
  intro ε hε
  have he' : 0 < ε/4 := by positivity
  obtain ⟨a,ha,b,hb,α,hα,F,hp,hh⟩ := refresh hS hg hs hm hd he hq he'
  let U := fun i d => g.score (F d) i
  let X := fresh a b T J U
  have hv (i) : Valid (X i) := (hp i).pair_valid (fun d => weight_valid _ _ _ _ ((hp i).valid d))
  have hq' := hq.marginal (d := T) (he.mono fun _ hi => ⟨hi.2.2.2.2,.inl hi.2.1⟩)
  have hx := both_fresh (F := F) hS hg ha hb hl hf hr ht hu hq' hp
  obtain ⟨Z,hz⟩ := hx _ he'
  refine ⟨Z,?_⟩
  filter_upwards [hh,hz] with i hi hi'
  have h₁ := integral_cost (hv i) (lattice_valid h hS Z (j i)) vacuum
  have h₂ := integral_cost (hv i) (lattice_valid h hS Z (j i)) (fieldMeasure (P i)).toMeasure
  refine (add_le_add h₁.1 h₂.2).trans_lt ?_
  exact (add_lt_add (add_lt_add hi.1 hi'.1) (add_lt_add hi.2 hi'.2)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score
end
