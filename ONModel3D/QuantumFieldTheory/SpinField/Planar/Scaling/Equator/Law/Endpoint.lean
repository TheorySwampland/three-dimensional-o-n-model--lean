module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Fixed

/-! On either end of any complete dilation orbit we may take a stationary
probability on its compact set of accumulation points. This gives a fixed
endpoint without assuming convergence of the orbit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {K H : Set X} {S : ℝ → X → X}
  {m δ D : X → ℝ} {r : ℝ}

theorem Axis.mono_set (a : Axis K S δ D r) (hs : H ⊆ K) : Axis H S δ D r where
  pos := a.pos
  continuous := a.continuous.mono hs
  mono := fun P hP => a.mono P ⟨hs hP.1, hP.2⟩
  rigid := fun P hP => a.rigid P ⟨hs hP.1, hP.2⟩

namespace Evolution

theorem on_invariant (h : Evolution K S m δ) (hs : H ⊆ K)
    (hi : ∀ P ∈ H, ∀ t, S t P ∈ H) : Evolution H S m δ where
  invariant := hi
  nonneg := fun P hP => h.nonneg P (hs hP)
  lower := fun P hP => h.lower P (hs hP)
  integrable := fun P hP => h.integrable P (hs hP)
  increment := fun P hP => h.increment P (hs hP)
  zero := fun P hP => h.zero P (hs hP)
  add := fun P hP => h.add P (hs hP)
  continuous := fun t => (h.continuous t).mono hs
  upper := h.upper.mono hs

variable {P Q : X} {L : Filter ℝ}

theorem shift_cluster (h : Evolution K S m δ) (hP : P ∈ K) (hQ : Q ∈ K)
    (he : MapClusterPt Q L (fun t => S t P)) (s : ℝ)
    (hs : Tendsto (s + ·) L L) : MapClusterPt (S s Q) L (fun t => S t P) := by
  have hm : map (fun t => S t P) L ≤ 𝓟 K :=
    le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall (h.invariant P hP)))
  have ht := (h.continuous s Q hQ).tendsto.mono_left
    (inf_le_inf_left (𝓝 Q) hm)
  refine MapClusterPt.of_comp hs ?_
  exact (he.tendsto_comp' ht).congrFun (Eventually.of_forall fun t => (h.add P hP s t).symm)

variable [T2Space X]

theorem fixed_cluster (h : Evolution K S m δ) (hc : IsCompact K)
    (a : Axis K S δ D r) (hP : P ∈ K) [L.NeBot] (hs : ∀ s : ℝ, Tendsto (s + ·) L L) :
    ∃ Q ∈ fixed K S, MapClusterPt Q L (fun t => S t P) := by
  let H := {Q | MapClusterPt Q L (fun t => S t P)}
  have hm : ∀ᶠ t in L, S t P ∈ K := Eventually.of_forall (h.invariant P hP)
  have hsub : H ⊆ K := fun _ hQ => hc.isClosed.mem_of_mapClusterPt hQ hm
  have hcl : IsClosed H := isClosed_setOfPred_clusterPt
  have hi : ∀ Q ∈ H, ∀ t, S t Q ∈ H :=
    fun _ hQ s => h.shift_cluster hP (hsub hQ) hQ s (hs s)
  obtain ⟨Q, _, hQ⟩ := hc.exists_mapClusterPt_of_frequently hm.frequently
  obtain ⟨R, hR, hf⟩ := (h.on_invariant hsub hi).fixed_nonempty
    (hc.of_isClosed_subset hcl hsub) ⟨Q, hQ⟩ (a.mono_set hsub)
  exact ⟨R, ⟨hsub hR, hf⟩, hR⟩

theorem fixed_at_ends (h : Evolution K S m δ) (hc : IsCompact K)
    (a : Axis K S δ D r) (hP : P ∈ K) :
    (∃ Q ∈ fixed K S, MapClusterPt Q atBot (fun t => S t P)) ∧
    (∃ Q ∈ fixed K S, MapClusterPt Q atTop (fun t => S t P)) := by
  constructor
  · refine h.fixed_cluster hc a hP fun s => tendsto_atBot.mpr fun b => ?_
    filter_upwards [eventually_le_atBot (b - s)] with t ht
    exact (le_sub_iff_add_le').mp ht
  · refine h.fixed_cluster hc a hP fun s => tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (b - s)] with t ht
    exact (sub_le_iff_le_add').mp ht

end Evolution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
