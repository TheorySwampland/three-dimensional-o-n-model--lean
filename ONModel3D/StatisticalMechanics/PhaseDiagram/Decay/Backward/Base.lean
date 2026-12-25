module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.StateRow
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Linear

/-! Further positive labels in the presence of a fixed table, for a boundary state, and the
mass as a linear function of one label. This is replica/coefficient.md (1) with a base table,
as used in replica/reserve.md, section 每个点先冻结一枚. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open MeasureTheory Filter
open Duration (Window windowed push_nonneg)
open Threshold (BoundaryState)
open Decay.Graph.State (mass image mass_limit)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W f : Window} {P Q : Multiset Window}

theorem mass_nonneg (h : BoundaryState β ν) (hij : i ≠ j) (hW : 0 ≤ W) (hP : ∀ g ∈ P, 0 ≤ g) :
    0 ≤ mass i j ν W P :=
  div_nonneg (Duration.windowed_nonneg h hij hP fun _ hg => Multiset.eq_of_mem_replicate hg ▸ hW)
    (Nat.cast_nonneg _)

/-- The mass as a linear function of one label. -/
def massMap (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W : Window)
    (P : Multiset Window) : Window →ₗ[ℝ] ℝ :=
  ((P.card + 1).factorial : ℝ)⁻¹ • Duration.slot i j ν (Multiset.replicate (P.card + 1) W) P

theorem massMap_apply (W f : Window) (P : Multiset Window) :
    massMap i j ν W P f = mass i j ν W (f ::ₘ P) := by
  rw [massMap, LinearMap.smul_apply, Duration.slot_apply, smul_eq_mul, mass, Multiset.card_cons,
    Duration.Power.windowed_flip, div_eq_inv_mul]

/-- One further label costs at most its response, also if the mass vanishes. -/
theorem mass_cons_le (h : BoundaryState β ν) (hij : i ≠ j) (hW : 0 ≤ W) (hf : 0 ≤ f)
    (hP : ∀ g ∈ P, 0 ≤ g) :
    mass i j ν W (f ::ₘ P) ≤ Decay.Graph.State.two i j ν f W * mass i j ν W P := by
  have hc := mass_limit (i := i) (j := j) h W (f ::ₘ P)
  simp only [Multiset.map_cons] at hc
  refine le_of_tendsto_of_tendsto' hc ((Decay.Graph.State.two_limit h f W).mul (mass_limit h W P))
    fun n => ?_
  have hP' : ∀ g ∈ P.map (image n), 0 ≤ g := fun g hg => by
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hg
    exact push_nonneg _ (hP w hw)
  have hJ : ∀ e : DyadicTorus n × Fin 3, 0 ≤ (fun _ => β) e := fun _ => h.pos.le
  have h0 : 0 ≤ Decay.Graph.mass Prod.fst (torusTarget (dyadicProjection n)) (fun _ => β) i j (image n W)
      (P.map (image n)) := div_nonneg (Product.table_nonneg hij hJ hP' fun g hg =>
        Multiset.eq_of_mem_replicate hg ▸ push_nonneg _ hW) (Nat.cast_nonneg _)
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1, mul_zero]
    by_contra hn
    have := Decay.Graph.Row.mass_pos hij hJ (push_nonneg _ hW) (push_nonneg _ hf) hP' (not_le.mp hn)
    exact this.ne h1
  · exact (div_le_iff₀ h1).mp
      (Decay.Graph.Row.mass_error hij hJ (push_nonneg _ hW) (push_nonneg _ hf) hP' h1).1

/-- A positive mass stays positive when labels are removed. -/
theorem mass_base_pos (h : BoundaryState β ν) (hij : i ≠ j) (hW : 0 ≤ W) (hP : ∀ g ∈ P, 0 ≤ g)
    (hQ : ∀ g ∈ Q, 0 ≤ g) (hm : 0 < mass i j ν W (P + Q)) : 0 < mass i j ν W Q := by
  induction P using Multiset.induction_on with
  | empty => rwa [zero_add] at hm
  | cons p P ih =>
    obtain ⟨hp, hP⟩ := Multiset.forall_mem_cons.mp hP
    have hPQ : ∀ g ∈ P + Q, 0 ≤ g := fun g hg => (Multiset.mem_add.mp hg).elim (hP g) (hQ g)
    refine ih hP ((mass_nonneg h hij hW hPQ).lt_of_ne fun h0 => ?_)
    rw [Multiset.cons_add] at hm
    exact ((mass_cons_le h hij hW hp hPQ).trans_eq (by rw [← h0, mul_zero])).not_gt hm

/-- The loss of one label `f` through further labels `P`, against the curvature in the presence
of the table `Q`. -/
theorem base_loss (h : BoundaryState β ν) (hij : i ≠ j) (hW : 0 ≤ W) (hf : 0 ≤ f)
    (hP : ∀ g ∈ P, 0 ≤ g) (hQ : ∀ g ∈ Q, 0 ≤ g) (hm : 0 < mass i j ν W (P + Q)) :
    mass i j ν W (f ::ₘ (P + Q)) / mass i j ν W (P + Q) ≤
        mass i j ν W (f ::ₘ Q) / mass i j ν W Q ∧
      (mass i j ν W (f ::ₘ Q) / mass i j ν W Q -
        mass i j ν W (f ::ₘ (P + Q)) / mass i j ν W (P + Q)) ^ 2 ≤
          P.card * ((mass i j ν W (f ::ₘ Q) / mass i j ν W Q) ^ 2 -
            mass i j ν W (f ::ₘ f ::ₘ Q) / mass i j ν W Q) := by
  have hq := mass_base_pos h hij hW hP hQ hm
  have l0 := mass_limit (i := i) (j := j) h W Q
  have l1 := mass_limit (i := i) (j := j) h W (f ::ₘ Q)
  have l2 := mass_limit (i := i) (j := j) h W (f ::ₘ f ::ₘ Q)
  have l3 := mass_limit (i := i) (j := j) h W (P + Q)
  have l4 := mass_limit (i := i) (j := j) h W (f ::ₘ (P + Q))
  simp only [Multiset.map_cons, Multiset.map_add] at l1 l2 l3 l4
  have r1 := l1.div l0 hq.ne'
  have r2 := l4.div l3 hm.ne'
  have key : ∀ᶠ n in atTop, _ ∧ _ := (l3.eventually (lt_mem_nhds hm)).mono fun n hn => by
    have hn' (S : Multiset Window) (hS : ∀ g ∈ S, 0 ≤ g) : ∀ g ∈ S.map (image n), 0 ≤ g :=
      fun g hg => by
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hg
        exact push_nonneg _ (hS w hw)
    have hs := Decay.Graph.Row.slope_base (f := image n f) hij (fun _ => h.pos.le)
      (push_nonneg _ hW) (push_nonneg _ hf) (hn' Q hQ) (hn' P hP) hn
    have hb := Decay.Graph.Row.bend_nonneg (f := image n f) hij (fun _ => h.pos.le)
      (push_nonneg _ hW) (push_nonneg _ hf) (fun g hg => (Multiset.mem_add.mp hg).elim
        (hn' P hP g) (hn' Q hQ g)) hn
    exact And.intro hs.1 (hs.2.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hb)
      (Nat.cast_nonneg _)))
  refine ⟨le_of_tendsto_of_tendsto r2 r1 (key.mono fun _ hn => hn.1),
    le_of_tendsto_of_tendsto ((r1.sub r2).pow 2)
      (((r1.pow 2).sub (l2.div l0 hq.ne')).const_mul _) (key.mono fun n hn => ?_)⟩
  have h2 := hn.2
  rw [Multiset.card_map] at h2
  exact h2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
