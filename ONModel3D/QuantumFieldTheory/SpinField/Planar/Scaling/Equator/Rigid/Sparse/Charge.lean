module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Balance

/-! At a single degree it suffices to read one charge word on any
locally dense set of configurations. The samples have no prescribed
common rate of convergence or common choice of lattice subsequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation Reflect
open Stress.Fusion.Charge (signs)
open FirstZero.Ball (Analytic)
open scoped Topology

variable {ν : State} {A : ℕ → Kernel 2} {d : ℕ → ℝ} {u v : ℕ → ℕ}
    {K L : Kernel 2} {Δ δ : ℝ} {m : ℕ}

def Read (A : ℕ → Kernel 2) (m : ℕ) : Prop :=
  ∃ x : Config 2 (m+m), Function.Injective x ∧
    closure {z | CauchySeq (fun j => channel (A j) (signs m m) z)} ∈ 𝓝 x

variable (hs : Read A m) (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (ha : Along A d u K Δ) (hb : Along A d v L δ) (hk : Analytic K) (hl : Analytic L)
    (hν : IsFreeBoundaryState betaChi ν) (hw : ∀ j, LatticeWord ν (A j))

include hs hu hv ha hb hk hl

theorem Read.canonical {p q : ℕ} (hp : p = m) (hq : q = m)
    {y : Config 2 (p+q)} (hi : Function.Injective y) :
    channel K (signs p q) y = channel L (signs p q) y := by
  subst p q
  let U := {z : Config 2 (m+m) | Function.Injective z}
  have ho : IsOpen U := UniqueCFT.isOpen_distinct_config _
  have h₁ : AnalyticOnNhd ℝ (channel K (signs m m)) U :=
    fun _ hz => analytic_channel hk _ hz
  have h₂ : AnalyticOnNhd ℝ (channel L (signs m m)) U :=
    fun _ hz => analytic_channel hl _ hz
  obtain ⟨x, hx, hc⟩ := hs
  refine h₁.eqOn_of_preconnected_of_eventuallyEq h₂
    (UniqueCFT.isPreconnected_distinct_config _) hx ?_ hi
  filter_upwards [hc, ho.eventually_mem hx] with z hz hzi
  have := mem_closure_iff_nhdsWithin_neBot.mp hz
  refine tendsto_nhds_unique_of_eventuallyEq
    (l := 𝓝[{z | CauchySeq (fun j => channel (A j) (signs m m) z)}] z)
    ((h₁ _ hzi).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((h₂ _ hzi).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hzi)] with w hw' hi'
  obtain ⟨_, ht⟩ := cauchySeq_tendsto_of_complete hw'
  exact (tendsto_nhds_unique (ha.charge (signs m m) hi') (ht.comp hu)).trans
    (tendsto_nhds_unique (hb.charge (signs m m) hi') (ht.comp hv)).symm

include hν hw

theorem Read.all_signs (b : Fin (m+m) → Bool) {x : Config 2 (m+m)} (hx : Function.Injective x) :
    channel K b x = channel L b x := by
  by_cases he : (plus b).length = (minus b).length
  · have hm := count b
    rw [ha.sort hν hw b hx, hb.sort hν hw b hx]
    exact hs.canonical hu hv ha hb hk hl (by omega) (by omega) (hx.comp (bijective b).1)
  rw [ha.unbalanced hν hw he hx, hb.unbalanced hν hw he hx]

theorem Read.agree : Agree K L (m+m) := by
  intro l x hx
  rw [ha.expand hν hw l hx, hb.expand hν hw l hx]
  exact Finset.sum_congr rfl fun b _ => congrArg (_ * ·)
    (hs.all_signs hu hv ha hb hk hl hν hw b hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse
end
