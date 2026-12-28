module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Balance

/-! Selection needs just the same charge order as the inversion test,
with no two-point input. A local Cauchy property first determines the
corresponding analytic charge function and then every real word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Stress.Fusion.Charge (signs)
open FirstZero.Ball (Analytic)
open scoped Topology

variable {ν : State} {A : ℕ → Kernel 2} {d : ℕ → ℝ} {u v : ℕ → ℕ}
    {K L : Kernel 2} {Δ δ : ℝ} {n : ℕ} {x : Config 2 n}

def Stable (A : ℕ → Kernel 2) : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    ∃ x : Config 2 (m+m), Function.Injective x ∧
      ∀ᶠ y in 𝓝 x, CauchySeq (fun j => channel (A j) (signs m m) y)

variable (hs : Stable A) (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (ha : Along A d u K Δ) (hb : Along A d v L δ) (hk : Analytic K) (hl : Analytic L)
    (hν : IsFreeBoundaryState betaChi ν) (hw : ∀ j, LatticeWord ν (A j))

include hs hu hv ha hb hk hl

theorem Stable.canonical {m q : ℕ} (hm : 2 ≤ m) (he : m = q)
    {y : Config 2 (m+q)} (hi : Function.Injective y) :
    channel K (signs m q) y = channel L (signs m q) y := by
  subst q
  let U := {z : Config 2 (m+m) | Function.Injective z}
  have h₁ : AnalyticOnNhd ℝ (channel K (signs m m)) U :=
    fun _ hz => analytic_channel hk _ hz
  have h₂ : AnalyticOnNhd ℝ (channel L (signs m m)) U :=
    fun _ hz => analytic_channel hl _ hz
  obtain ⟨z, hz, hc⟩ := hs m hm
  refine h₁.eqOn_of_preconnected_of_eventuallyEq h₂
    (UniqueCFT.isPreconnected_distinct_config _) hz ?_ hi
  filter_upwards [hc, (UniqueCFT.isOpen_distinct_config _).eventually_mem hz] with w hwi h'
  obtain ⟨_, ht⟩ := cauchySeq_tendsto_of_complete hwi
  exact (tendsto_nhds_unique (ha.charge (signs m m) h') (ht.comp hu)).trans
    (tendsto_nhds_unique (hb.charge (signs m m) h') (ht.comp hv)).symm

include hν hw

theorem Stable.all_signs (hn : 4 ≤ n) (b : Fin n → Bool) (hx : Function.Injective x) :
    channel K b x = channel L b x := by
  by_cases he : (plus b).length = (minus b).length
  · have hm : 2 ≤ (plus b).length := by have := count b; omega
    rw [ha.sort hν hw b hx, hb.sort hν hw b hx]
    exact hs.canonical hu hv ha hb hk hl hm he (hx.comp (bijective b).1)
  rw [ha.unbalanced hν hw he hx, hb.unbalanced hν hw he hx]

theorem Stable.real (hn : 4 ≤ n) (l : Fin n → Fin 2) (hx : Function.Injective x) :
    K n l x = L n l x := by
  rw [ha.expand hν hw l hx, hb.expand hν hw l hx]
  exact Finset.sum_congr rfl fun b _ => congrArg (_ * ·)
    (hs.all_signs hu hv ha hb hk hl hν hw hn b hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect
end
