module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Layer

/-! Connected components for the next gas. Distinct members of an allowed family are separated at the preceding scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I : Type*} {G : Gas I} {s t : Finset I} {c d : Finset (Finset I)}

def pieces (G : Gas I) (s : Finset I) := s.powerset.filter G.Connected

def blocks (G : Gas I) : Gas (Finset I) where
  clash u v := u = v ∨ ¬ G.Apart u v
  self _ := .inl rfl
  symm := fun {_ _} h => h.imp Eq.symm fun hn he => hn he.flip

def cover (c : Finset (Finset I)) := c.biUnion id

def Pack (G : Gas I) (s : Finset I) (c : Finset (Finset I)) :=
  c ∈ (blocks G).families (pieces G s)

theorem Pack.piece (h : Pack G s c) (ht : t ∈ c) : t ⊆ s ∧ G.Connected t := by
  have hh := ((blocks G).mem_families.mp h).1 ht
  rw [pieces,mem_filter,mem_powerset] at hh
  exact hh

theorem Pack.apart (h : Pack G s c) {u v : Finset I} (hu : u ∈ c) (hv : v ∈ c)
    (hne : u ≠ v) : G.Apart u v := by
  by_contra hn
  exact hne (((blocks G).mem_families.mp h).2 u hu v hv (.inr hn))

theorem Pack.inside (h : Pack G s c) : cover c ⊆ s := by
  intro x hx
  obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
  exact (h.piece hu).1 hx

theorem Pack.join (h : Pack G s c) (g : Pack G t d) (hd : G.Apart s t) :
    Pack G (s ∪ t) (c ∪ d) := by
  have he : (blocks G).Apart c d := by
    intro u hu v hv hc
    have hi := hd.restrict (h.piece hu).1 (g.piece hv).1
    rcases hc with rfl|hn
    · obtain ⟨i,hi'⟩ := (h.piece hu).2.1
      exact hi i hi' i hi' (G.self _)
    exact hn hi
  have hf := (((blocks G).mem_families.mp h).2).union
    (((blocks G).mem_families.mp g).2) he
  refine (blocks G).mem_families.mpr ⟨?_,hf.mono (fun _ hu => ?_)⟩
  swap
  · simpa only [mem_union] using hu
  intro u hu
  rw [pieces,mem_filter,mem_powerset]
  rcases mem_union.mp hu with hv|hv
  · exact ⟨(h.piece hv).1.trans subset_union_left,(h.piece hv).2⟩
  exact ⟨(g.piece hv).1.trans subset_union_right,(g.piece hv).2⟩

theorem Pack.mono (h : Pack G s c) (hst : s ⊆ t) : Pack G t c :=
  (blocks G).mem_families.mpr ⟨fun _ hu => mem_filter.mpr
    ⟨mem_powerset.mpr ((h.piece hu).1.trans hst),(h.piece hu).2⟩,
    ((blocks G).mem_families.mp h).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
