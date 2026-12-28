module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Limit

/-! For a given block kernel, convergence of the initial finite
marginals implies convergence of the joint experiment, including an
arbitrarily large finite terminal window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open MeasureTheory ProbabilityTheory Filter
open UniqueCFT.Report (Law)
open Letter (Sensor Word)
open scoped Topology

variable {E A H : Type} [MeasurableSpace E] {μ : Measure E}
    {r k m n N : ℕ} {a : E → Site → H} {z : E → Site → A}

def word (n : ℕ) (a : E → Site → H) := window (box n) ∘ a

theorem word_measurable [MeasurableSpace H] (n : ℕ) (ha : Measurable a) :
    Measurable (word n a) := (measurable_window _).comp ha

theorem split_event [IsFiniteMeasure μ] [Fintype H] [MeasurableSpace H]
    [MeasurableSingletonClass H] {f : E → H} (hf : Measurable f) (s : Set E) :
    μ.real s = ∑ w, μ.real {e | f e = w ∧ e ∈ s} := by
  have h := sum_measureReal_preimage_singleton (μ := μ.restrict s)
    Finset.univ (f := f) (fun i _ => hf (measurableSet_singleton i))
  rw [Finset.coe_univ,Set.preimage_univ,measureReal_restrict_apply_univ] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => measureReal_restrict_apply (hf (measurableSet_singleton i))

variable [Fintype A] {K : Site → Word H r → Law A}

/-- Unnormalized sampling identity. It suffices to check the
initial window that actually supplies the requested terminal box. -/
def Linked (μ : Measure E) (a : E → Site → H) (z : E → Site → A)
    (K : Site → Word H r → Law A) : Prop :=
  ∀ N (w : Word H (combine N r)) (v : Word A N),
    μ.real {e | word (combine N r) a e = w ∧ word N z e = v} =
      μ.real {e | word (combine N r) a e = w} * (transition K w).mass v

variable [IsProbabilityMeasure μ] [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace A] [MeasurableSingletonClass A]

theorem Linked.atoms (h : Linked μ a z K) (ha : Measurable a) (hz : Measurable z)
    (hn : n ≤ N) (hk : k ≤ combine N r) (y : Word A n) (u : Word H k) (v : Word A N) :
    (observed μ (word k a) (word N z) (word n z)).real {(y,u,v)} =
      ({y} : Set (Word A n)).indicator 1 (extract hn v) *
        ∑ w, μ.real {e | word (combine N r) a e = w} * (transition K w).mass v *
          ({u} : Set (Word H k)).indicator 1 (extract hk w) := by
  rw [observed,map_measureReal_apply
    ((word_measurable n hz).prodMk ((word_measurable k ha).prodMk (word_measurable N hz)))
    (measurableSet_singleton _),split_event (word_measurable (combine N r) ha),Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← h N w v]
  have he : {e | word (combine N r) a e = w ∧
      e ∈ (fun e => (word n z e,word k a e,word N z e)) ⁻¹' {(y,u,v)}} =
      {e | word (combine N r) a e = w ∧ word N z e = v ∧
        extract hn v = y ∧ extract hk w = u} := by
    ext e
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_singleton_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨ha',hy,hu,hv⟩
      exact ⟨ha',hv,hv ▸ hy,ha' ▸ hu⟩
    · rintro ⟨ha',hv,hy,hu⟩
      exact ⟨ha',(congrArg (extract hn) hv).trans hy,(congrArg (extract hk) ha').trans hu,hv⟩
  rw [he]
  by_cases hy : extract hn v = y <;> by_cases hu : extract hk w = u <;> simp [hy,hu]

theorem Linked.limit (h : Linked μ a z K) (ha : Measurable a) (hz : Measurable z)
    (ν : ProbabilityMeasure (SpinConfiguration 2))
    {c : ℕ → Site} {L : ℕ → ℕ} (Q : ∀ i, Sensor H (c i) (L i))
    (hm : m ≤ n) (hn : n ≤ N) (hk : k ≤ combine m r)
    (ht : ∀ w : Word H (combine N r), Tendsto (fun i => (Q i).mass ν w)
      atTop (𝓝 (μ.real {e | word (combine N r) a e = w})))
    (p : Word A n × Word H k × Word A N) :
    Tendsto (fun i => ((one (Q i) r K).sample (outer n N) (root hk) (glue n N) ν).real {p})
      atTop (𝓝 ((observed μ (word k a) (word N z) (word n z)).real {p})) := by
  obtain ⟨y,u,v⟩ := p
  rw [h.atoms ha hz hn (initial hm hn hk)]
  simp_rw [initial_mass ν _ K hm hn hk]
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun w _ =>
    ((ht w).mul_const _).mul_const _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
