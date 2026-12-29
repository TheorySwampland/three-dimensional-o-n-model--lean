module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic.Action

/-! Propagate a simultaneous site and alphabet permutation through
a private observation, arbitrarily many restarts and finally every
finite marginal of the stationary law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit

open Reference Reading MeasureTheory Filter Layer
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A Ω : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Ω] {m : ℕ} {K : Channel (width m) A}
    {p q : Letters A} {u : Equiv.Perm Site} {v : Equiv.Perm A}

theorem measurable_relabel (u : Equiv.Perm Site) (v : Equiv.Perm A) :
    Measurable (relabel u v) :=
  Measurable.of_eval fun i => (measurable_of_finite v.symm).comp (measurable_pi_apply (u i))

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem relabel_preimage (u : Equiv.Perm Site) (v : Equiv.Perm A) (S : Finset Site)
    (a : ↥S → A) :
    relabel u v ⁻¹' event S a =
      event (S.map u.toEmbedding) (v ∘ a ∘ (S.equivMap u.toEmbedding).symm) := by
  let e := S.equivMap u.toEmbedding
  ext x
  change S.restrict (relabel u v x) = a ↔
    (S.map u.toEmbedding).restrict x = v ∘ a ∘ e.symm
  constructor
  · intro h
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    change x (u i.val) = v (a (e.symm (e i)))
    rw [e.symm_apply_apply]
    exact (v.apply_symm_apply _).symm.trans (congrArg v (congrFun h i))
  intro h
  funext i
  have hi : x (u i.val) = v (a (e.symm (e i))) := congrFun h (e i)
  rw [e.symm_apply_apply] at hi
  exact (congrArg v.symm hi).trans (v.symm_apply_apply _)

theorem relabel_entry (p : Letters A) (u : Equiv.Perm Site) (v : Equiv.Perm A)
    (S : Finset Site) (a : ↥S → A) :
    entries (p.map (relabel u v)) S a =
      entries p (S.map u.toEmbedding) (v ∘ a ∘ (S.equivMap u.toEmbedding).symm) := by
  change ((p.map (relabel u v)).toMeasure (event S a)).toReal = _
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply (measurable_relabel u v)
    (measurable_event S a),relabel_preimage]
  rfl

theorem invariant_draw (U : Reference.Sensor Ω A) {μ : ProbabilityMeasure Ω}
    {T : Ω → Ω} (ht : MeasurePreserving T μ.toMeasure μ.toMeasure)
    (hr : ∀ x i a, (U.read (T x) i).mass (v.symm a) = (U.read x (u i)).mass a) :
    (U.draw μ).map (relabel u v) = U.draw μ := by
  apply entries_injective
  funext S a
  let e := S.equivMap u.toEmbedding
  let F (x : Ω) := ∏ i : ↥S, (U.read x i).mass (a i)
  have hm : Measurable F :=
    Finset.measurable_prod _ fun i _ => U.measurable i (a i)
  have he (x : Ω) : (∏ i : ↥(S.map u.toEmbedding),
      (U.read x i).mass ((v ∘ a ∘ e.symm) i)) = F (T x) := by
    refine (Fintype.prod_equiv e _ _ fun i => ?_).symm
    rw [Function.comp_apply,Function.comp_apply,e.symm_apply_apply]
    exact (congrArg (U.read (T x) i.val).mass (v.symm_apply_apply (a i))).symm.trans
      (hr x i.val (v (a i)))
  rw [relabel_entry,U.draw_entries,U.draw_entries]
  refine (integral_congr_ae (.of_forall he)).trans ?_
  exact (integral_map ht.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
    (by rw [ht.map_eq])

theorem invariant_iterate
    (hr : ∀ x i a, (K.rule (K.input (relabel u v x) i)).mass (v.symm a) =
      (K.rule (K.input x (u i))).mass a)
    (hp : p.map (relabel u v) = p) (n : ℕ) :
    (K.push^[n] p).map (relabel u v) = K.push^[n] p := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact invariant_draw K.sensor (T := relabel u v)
      ⟨measurable_relabel _ _,congrArg ProbabilityMeasure.toMeasure ih⟩ hr

theorem invariant_limit
    (hr : ∀ x i a, (K.rule (K.input (relabel u v x) i)).mass (v.symm a) =
      (K.rule (K.input x (u i))).mass a)
    (hp : p.map (relabel u v) = p)
    (ht : ∀ S a, Tendsto (fun n => entries (K.push^[n] p) S a) atTop (𝓝 (entries q S a))) :
    q.map (relabel u v) = q := by
  apply entries_injective
  funext S a
  rw [relabel_entry]
  refine tendsto_nhds_unique (ht _ _) ((ht S a).congr fun n => ?_)
  exact ((congrArg (fun r => entries r S a) (invariant_iterate hr hp n)).symm.trans
    (relabel_entry _ u v S a))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit
end
