module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Prediction

/-! Transfer an expansion across a restart discrepancy smaller than every fixed power of the speed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ℕ} {a w : ℕ → ℝ} {x : ℕ → X} {p q : Family ℕ X E} {u : Family ℕ X X}

variable {z : ℕ → X} {m : ℕ} {y : ℕ → E}

omit [NormedSpace ℝ X] [NormedSpace ℝ E] in
theorem Agree.at_scale {f g : ℕ → ℕ → E} (he : Agree l w f g)
    (hw : ∀ᶠ n in l, 0 ≤ w n) (x : ℕ → X) (m : ℕ) :
    Agree l (scale x w m) f g := by
  have h : (fun n => w n ^ m) =O[l] scale x w m := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [hw] with n hn
    rw [Real.norm_of_nonneg (pow_nonneg hn _)]
    exact le_add_of_nonneg_left (norm_nonneg _)
  intro N
  filter_upwards [he (m*N)] with k hk
  simp only [pow_mul] at hk
  exact hk.trans (h.pow N)

omit [NormedSpace ℝ X] in
theorem restart_bound (hx : x =O[l] w)
    (he : ∀ N : ℕ, (fun i => z i - x i) =O[l] fun i => w i^N) :
    z =O[l] w := by
  have h := he 1
  simp only [pow_one] at h
  exact (h.add hx).congr_left fun _ => sub_add_cancel _ _

/-- A restarted law and the law after a true step can differ at every index.
Agreement to every power is sufficient for the change of base. -/
theorem Translates.restart (h : Translates l w z p q)
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) (hw : PositiveScale l w)
    (hx : x =O[l] w) (he : ∀ N : ℕ, (fun i => z i - x i) =O[l] fun i => w i^N) :
    Translates l w x p q := by
  have hz := restart_bound hx he
  refine Translates.of_evaluation hp hq hw (hx.trans_tendsto hw.zero) ?_
  intro y hy
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  let Y := fun _ : ℕ => y
  have hY : ∀ᶠ k in atTop, Y k =O[l ×ˢ ⊤] (w ∘ Prod.fst) :=
    Eventually.of_forall fun _ => hy
  have he' : Agree l w (fun _ => z) (fun _ => x) :=
    fun N => Eventually.of_forall fun _ => he N
  have ht' := (he'.reindex ht).add (Agree.refl Y)
  exact (h.values_at hp hq hw.zero (hz.trans_tendsto hw.zero) ht hY).trans
    (ht'.values_left (bounded_reindex hp ht) (hw.zero.comp ht)
      (Eventually.of_forall fun _ => (hz.comp_tendsto ht).add hy)
      (Eventually.of_forall fun _ => (hx.comp_tendsto ht).add hy))

theorem restart (hp : BoundedCoeff l p) (hw : PositiveScale l w) (hm : 0 < m)
    (hx : x =O[l] w) (he : ∀ N : ℕ, (fun i => z i - x i) =O[l] fun i => w i^N)
    (h : Agree l (scale z w m) (values p (fun _ => z)) (fun _ => y)) :
    Agree l (scale x w m) (values p (fun _ => x)) (fun _ => y) := by
  have hz := restart_bound hx he
  have he' : Agree l w (fun _ => z) (fun _ => x) :=
    fun N => Eventually.of_forall fun _ => he N
  have hv := he'.values_left hp hw.zero (Eventually.of_forall fun _ => hz)
    (Eventually.of_forall fun _ => hx)
  have hr := hv.symm.trans (h.of_scale (scale_bound hw.zero hz hm))
  exact hr.at_scale (hw.pos.mono fun _ hi => hi.le) x m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
