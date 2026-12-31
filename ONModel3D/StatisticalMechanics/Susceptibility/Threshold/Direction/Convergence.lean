module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Interface
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Joint limits of separated kernels. The spatial coordinates are free
to vary with the mesh, including the position of the inner insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open Filter
open scoped Topology

def PairLimit (M : ℕ → Pair) (m : Pair) : Prop :=
  ∀ x z, x ≠ z → Tendsto (fun p : ℕ × Point × Point => M p.1 p.2.1 p.2.2)
    (atTop ×ˢ 𝓝 (x,z)) (𝓝 (m x z))

def TripleLimit (F : ℕ → Triple) (f : Triple) : Prop :=
  ∀ y x z, x ≠ z → y ≠ x → y ≠ z →
    Tendsto (fun p : ℕ × Point × Point × Point => F p.1 p.2.1 p.2.2.1 p.2.2.2)
      (atTop ×ˢ 𝓝 (y,x,z)) (𝓝 (f y x z))

variable {M : ℕ → Pair} {m : Pair} {F : ℕ → Triple} {f : Triple}

/-- Fix the insertion centre while retaining the joint limit in both magnetic legs. -/
theorem TripleLimit.fixed (hf : TripleLimit F f) (y x z : Point)
    (hxz : x ≠ z) (hyx : y ≠ x) (hyz : y ≠ z) :
    Tendsto (fun p : ℕ × Point × Point => F p.1 y p.2.1 p.2.2)
      (atTop ×ˢ 𝓝 (x,z)) (𝓝 (f y x z)) :=
  (hf y x z hxz hyx hyz).comp
    (tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd))

/-- Uniformity on compact separated sets follows without continuity of the
lattice approximants, which can be constant on cells. -/
theorem PairLimit.uniform (hm : PairLimit M m) {K : Set (Point × Point)}
    (hK : IsCompact K) (hs : ∀ p ∈ K, p.1 ≠ p.2) :
    TendstoUniformlyOn (fun i => Function.uncurry (M i)) (Function.uncurry m) atTop K := by
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε p hp => ?_)
  obtain ⟨a,ha,b,hb,he⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (hm _ _ (hs p hp)) _ (half_pos hε))
  refine ⟨{q | b q} ∩ K, inter_mem (mem_nhdsWithin_of_mem_nhds hb) self_mem_nhdsWithin,
    ha.mono fun i hi q hq => ?_⟩
  have ht : Tendsto (fun j => M j q.1 q.2) atTop (𝓝 (m q.1 q.2)) :=
    (hm _ _ (hs q hq.2)).comp (tendsto_id.prodMk tendsto_const_nhds)
  have h₁ : dist (m q.1 q.2) (m p.1 p.2) ≤ ε / 2 :=
    le_of_tendsto (ht.dist tendsto_const_nhds) (ha.mono fun _ hj => (he hj hq.1).le)
  have h₂ : dist (m p.1 p.2) (M i q.1 q.2) < ε / 2 := by
    rw [dist_comm]
    exact he hi hq.1
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt h₁ h₂).trans_eq (add_halves ε))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
end
