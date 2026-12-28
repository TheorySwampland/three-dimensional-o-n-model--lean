module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Link
import ONModel3D.StatisticalMechanics.Cylinder

/-! Uniform separation for a private block update of a limiting
initial letter law. Visits only have to approximate initial letter
masses. Their local comparison concerns a single reference box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open MeasureTheory ProbabilityTheory Filter
open NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (error)
open UniqueCFT.Report (Law)
open Letter (Sensor Word)
open scoped Topology

theorem of_boxes {E U A Y : Type} [MeasurableSpace E] [MeasurableSpace U]
    [MeasurableSpace A] [MeasurableSpace Y] [StandardBorelSpace U] [StandardBorelSpace A]
    [Nonempty U] [Nonempty A] {μ : Measure E} [IsProbabilityMeasure μ]
    {x : E → U} {z : E → Site → A} {R : E → Y} {n : ℕ} {C : ℝ}
    (hx : Measurable x) (hz : Measurable z) (hR : Measurable R)
    (h : ∀ N ≥ n, error μ x (word N z) R ≤ C) :
    error μ x z R ≤ C := by
  apply of_windows hx hz hR
  intro S
  obtain ⟨N,hn,hS⟩ := ((eventually_ge_atTop n).and (eventually_subset_box S)).exists
  let f (v : Word A N) (i : ↥S) := v ⟨i.val,hS i.property⟩
  have hf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply (⟨i.val,hS i.property⟩ : ↥(box N))
  have hm := word_measurable N hz
  obtain ⟨s,hs,he⟩ := witness μ hx (hf.comp hm) hR
  have hh := (difference_le μ hx hm hR
    ((measurable_id.prodMap (measurable_id.prodMap hf)) hs)).trans (h N hn)
  change error μ x (f ∘ word N z) R ≤ C
  rw [he,← map_observed μ hx hm hR hf,← map_separate μ x hm hR hf,
    map_measureReal_apply (measurable_id.prodMap (measurable_id.prodMap hf)) hs,
    map_measureReal_apply (measurable_id.prodMap (measurable_id.prodMap hf)) hs]
  exact hh

/-- The realizing sequence may depend on the finite terminal box.
Only the corresponding parent box is required at the initial scale. -/
def Visits {E A H : Type} [MeasurableSpace E] [Fintype A] [Fintype H]
    [MeasurableSpace A] [MeasurableSingletonClass A] {r : ℕ}
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (μ : Measure E)
    (a : E → Site → H) (K : Site → Word H r → Law A) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ N ≥ n, ∃ (c : ℕ → Site) (L : ℕ → ℕ) (Q : ∀ i, Sensor H (c i) (L i)),
    (∀ w : Word H (combine N r), Tendsto (fun i => (Q i).mass ν w)
      atTop (𝓝 (μ.real {e | word (combine N r) a e = w}))) ∧
    ∀ᶠ i in atTop, (one (Q i) r K).output.Small n (domain n) δ

theorem separation {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ {E A H : Type} [MeasurableSpace E] [Fintype A] [Fintype H]
        [MeasurableSpace A] [MeasurableSpace H] [StandardBorelSpace A] [StandardBorelSpace H]
        [Nonempty A] [Nonempty H] {μ : Measure E} [IsProbabilityMeasure μ]
        {a : E → Site → H} {z : E → Site → A} {r k m n : ℕ} {K : Site → Word H r → Law A},
        k ≤ combine m r → m ≤ n → Measurable a → Measurable z → Linked μ a z K →
        (m+16 ≤ n → Visits ν μ a K n δ) →
        error μ (word k a) z (word n z) ≤ C * (1+(n:ℝ))^2 * Real.exp (-(c*((n:ℝ)-m))) := by
  obtain ⟨ε,C,hε,hC,hc⟩ := Probe.uniform
  obtain ⟨δ,hδ,hd⟩ := Letter.data hν ht hε
  refine ⟨δ,prefactor C,rate,hδ,prefactor_pos hC,rate_pos,?_⟩
  intro E A H _ _ _ _ _ _ _ _ _ μ _ a z r k m n K hk hm ha hz h hv
  rcases lt_or_ge n (m+16) with hs | hl
  · exact (error_le_one _ _ _ (word_measurable n hz)).trans (short hC hs)
  apply of_boxes (n := n) (word_measurable k ha) hz (word_measurable n hz)
  intro N hn
  obtain ⟨c,L,Q,hq,hs⟩ := hv hl N hn
  let μ' (i : ℕ) := (one (Q i) r K).sample (outer n N) (root hk) (glue n N) ν
  have : ∀ i, IsProbabilityMeasure (μ' i) := fun _ => sample_probability ..
  refine finite_limit (μ' := μ') (x' := fun _ p => p.2.1) (z' := fun _ p => p.2.2)
    (R' := fun _ => Prod.fst) (word_measurable k ha) (word_measurable N hz)
    (word_measurable n hz) (fun _ => ⟨measurable_snd.fst,measurable_snd.snd,measurable_fst⟩)
    ?_ ?_
  · intro p
    simp only [observed,show (fun q : Word A n × Word H k × Word A N => (q.1,q.2.1,q.2.2)) =
      id from rfl,Measure.map_id]
    exact h.limit ha hz ν Q hm hn hk hq p
  · filter_upwards [hs] with i hi
    apply estimate (m := m) (n := n) hε hC hc measurable_snd.fst measurable_snd.snd measurable_fst
    apply hd measurable_snd.fst measurable_snd.snd measurable_fst
    intro _
    have hT : Disjoint (outer n N) (domain n) :=
      Finset.disjoint_left.mpr fun _ ho hd' =>
        (Finset.mem_sdiff.mp ho).2 (Critical.Cut.box_subset (Nat.sub_le n 4) hd')
    exact ⟨(one (Q i) r K).model (outer n N) (root hk) (glue n N) ν hT hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
