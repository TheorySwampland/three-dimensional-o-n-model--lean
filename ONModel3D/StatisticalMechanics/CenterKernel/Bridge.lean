module

public import ONModel3D.StatisticalMechanics.CenterKernel.Test

/-! The bonds crossing an inner volume boundary. The same endpoints
must work for both outer columns. This encodes the one-sided and
two-sided geometries of center-kernel/durable.md, lines 3–23. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {B D S U V Γ : Finset Site}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}

open XY.Current

def bridges (D U : Finset Site) : Finset LatticeBond :=
  (internalBonds U).filter fun e =>
    (e.1 ∈ D ∧ target e ∉ D) ∨ (e.1 ∉ D ∧ target e ∈ D)

def inside (D : Finset Site) (e : LatticeBond) : Site :=
  if e.1 ∈ D then e.1 else target e

def outside (D : Finset Site) (e : LatticeBond) : Site :=
  if e.1 ∈ D then target e else e.1

theorem mem_bridges {e : LatticeBond} : e ∈ bridges D U ↔
    (e.1 ∈ U ∧ target e ∈ U) ∧ ((e.1 ∈ D ∧ target e ∉ D) ∨ (e.1 ∉ D ∧ target e ∈ D)) := by
  rw [bridges,Finset.mem_filter,mem_internal]

theorem inside_mem {e : LatticeBond} (h : e ∈ bridges D U) : inside D e ∈ D := by
  unfold inside
  rcases (mem_bridges.mp h).2 with h | h <;> simp [h.1,h.2]

theorem outside_mem {e : LatticeBond} (h : e ∈ bridges D U) : outside D e ∈ U \ D := by
  obtain ⟨⟨ha,hb⟩,hd⟩ := mem_bridges.mp h
  unfold outside
  rw [Finset.mem_sdiff]
  rcases hd with h | h <;> simp [h.1,h.2,ha,hb]

variable {T : Finset Site}

/-- The cut after one layer. Each bond points from a site of S to a
site of T after reorientation. The two endpoint maps are injective. -/
structure Cut (D S T U V : Finset Site) : Prop where
  small : S ⊆ D
  left : D ⊆ U
  right : D ⊆ V
  same : bridges D U = bridges D V
  start : ∀ e ∈ bridges D U, inside D e ∈ S
  finish : ∀ e ∈ bridges D U, outside D e ∈ T
  start_inj : Set.InjOn (inside D) (bridges D U : Set LatticeBond)
  finish_inj : Set.InjOn (outside D) (bridges D U : Set LatticeBond)

theorem Cut.swap (h : Cut D S T U V) : Cut D S T V U := by
  refine ⟨h.small,h.right,h.left,h.same.symm,?_,?_,?_,?_⟩ <;> rw [← h.same]
  · exact h.start
  · exact h.finish
  · exact h.start_inj
  · exact h.finish_inj

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
