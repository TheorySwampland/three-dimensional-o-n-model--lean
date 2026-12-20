module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Joint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Visible

/-! A finite open-edge record away from the distinguished bond.
Only the recorded support is used to choose paths, as in
scalar-phase/finite.md, lines 31–52. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology

open MeasureTheory
open scoped Classical

variable {e : LatticeBond} {S H : Finset LatticeBond} {U : Set Net}

def pin (e : LatticeBond) (a : Flag) : Set Net := {ω | ticket e ω = a}

theorem measurableSet_pin (e : LatticeBond) (a : Flag) : MeasurableSet (pin e a) := by
  have h : Measurable (ticket e) :=
    ((measurable_pi_apply e).comp measurable_fst).prodMk ((measurable_pi_apply e).comp measurable_snd)
  exact h (measurableSet_singleton _)

def traceEdges (S : Finset LatticeBond) (ω : Net) : Finset LatticeBond :=
  S.filter (fun d => ticket d ω ≠ (0,0))

theorem ticket_ne (ω : Net) (d : LatticeBond) : ticket d ω ≠ (0,0) ↔ d ∈ support ω := by
  simp only [ticket,ne_eq,Prod.mk.injEq,support,Set.mem_ofPred_eq,not_and_or]

theorem mem_trace (d : LatticeBond) (ω : Net) :
    d ∈ traceEdges S ω ↔ d ∈ S ∧ d ∈ support ω := by
  rw [traceEdges,Finset.mem_filter,ticket_ne]

theorem trace_eq (S : Finset LatticeBond) (ω : Net) :
    (traceEdges S ω : Set LatticeBond) = support ω ∩ ↑S := by
  ext d
  exact (mem_trace d ω).trans and_comm

theorem measurable_trace (S : Finset LatticeBond) : Measurable (traceEdges S) := by
  refine measurable_to_countable' fun H => ?_
  have h : traceEdges S ⁻¹' {H} = {ω | ∀ d, d ∈ S ∧ d ∈ support ω ↔ d ∈ H} := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_ofPred_eq,Finset.ext_iff,mem_trace]
  rw [h,Set.ofPred_forall]
  refine MeasurableSet.iInter fun d => ?_
  by_cases hm : d ∈ S <;> by_cases hd : d ∈ H <;>
    simp only [hm,hd,true_and,false_and,iff_true,iff_false] <;>
    first | exact measurableSet_support _ | exact (measurableSet_support _).compl |
      exact MeasurableSet.const _

def patterns (S : Finset LatticeBond) (U : Set Net) :=
  S.powerset.filter (fun H => ∃ ω ∈ U, traceEdges S ω = H)

theorem Local.eq_preimage (hu : Local S U) : U = traceEdges S ⁻¹' ↑(patterns S U) := by
  ext ω
  change ω ∈ U ↔ traceEdges S ω ∈ patterns S U
  rw [patterns,Finset.mem_filter]
  refine ⟨fun h => ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),ω,h,rfl⟩,?_⟩
  rintro ⟨_,τ,hτ,he⟩
  exact (hu τ ω fun d hd => by simpa only [mem_trace,hd,true_and] using
    (show d ∈ traceEdges S τ ↔ d ∈ traceEdges S ω by rw [he])).mp hτ

theorem Local.measurable (hu : Local S U) : MeasurableSet U :=
  hu.eq_preimage ▸ (measurable_trace S (patterns S U).measurableSet)

theorem Local.pin_mass (hu : Local S U) (μ : Measure Net) [IsFiniteMeasure μ] (e : LatticeBond)
    (a : Flag) :
    μ.real (U ∩ pin e a) =
      ∑ H ∈ patterns S U, μ.real (traceEdges S ⁻¹' {H} ∩ pin e a) := by
  conv_lhs => rw [hu.eq_preimage]
  rw [← measureReal_restrict_apply (measurable_trace S (patterns S U).measurableSet),
    ← sum_measureReal_preimage_singleton (patterns S U)
      (fun H _ => measurable_trace S (measurableSet_singleton H))]
  exact Finset.sum_congr rfl fun H _ => measureReal_restrict_apply
    (measurable_trace S (measurableSet_singleton H))

def row (H : Finset LatticeBond) (d : LatticeBond) : Finset Flag :=
  if d ∈ H then Finset.univ.erase (0,0) else {(0,0)}

theorem mem_row (H : Finset LatticeBond) (d : LatticeBond) (ω : Net) :
    ticket d ω ∈ row H d ↔ (d ∈ support ω ↔ d ∈ H) := by
  by_cases hd : d ∈ H <;> simp [row,hd,← ticket_ne]

theorem trace_pin_eq (he : e ∉ S) (hh : H ⊆ S) (a : Flag) :
    traceEdges S ⁻¹' {H} ∩ pin e a =
      boxEvent (insert e S) (fun d => if d = e then {a} else row H d) := by
  ext ω
  simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,pin,Set.mem_ofPred_eq,
    boxEvent,Finset.forall_mem_insert,ite_true,Finset.mem_singleton]
  have hd (d) (h : d ∈ S) : d ≠ e := ne_of_mem_of_not_mem h he
  constructor
  · rintro ⟨h,rfl⟩
    refine ⟨rfl,fun d hds => ?_⟩
    rw [ite_eq_right (hd d hds),mem_row,← h,mem_trace,and_iff_right hds]
  · rintro ⟨h,h'⟩
    refine ⟨Finset.ext fun d => ?_,h⟩
    rw [mem_trace]
    by_cases hds : d ∈ S
    · have h₁ := h' d hds
      rw [ite_eq_right (hd d hds),mem_row] at h₁
      exact (and_iff_right hds).trans h₁
    · simp [hds,mt (@hh d) hds]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
