module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Continue

/-! One charge order per even degree. The positive charges precede
the negative charges. Its inversion patch is continued before any
reordering, so no common open region for the real words is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Stress.Fusion.Charge (signs coefficient)
open Stress.Fusion.Odd (coeff)
open FirstZero.Ball (Away Analytic)
open UniqueCFT.Kelvin (positions)
open UniqueCFT.Tube (ordered_nonempty ordered_injective ordered_open)
open scoped Topology

variable {ν : State} {n : ℕ} {K : Kernel 2} {x : Config 2 n}
    {A : ℕ → Kernel 2} {d : ℕ → ℝ} {u : ℕ → ℕ} {Δ : ℝ}

/-- A single signed correlation at each length, on one local patch. -/
def Balanced (A : ℕ → Kernel 2) (d : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    ∃ x : Config 2 (m+m), Function.Injective x ∧ Away x ∧
      ∀ᶠ y in 𝓝 x, Tendsto (fun j => channel (A j) (signs m m) (positions y) -
        FirstZero.Ball.weight (d j) y * channel (A j) (signs m m) y) atTop (𝓝 0)

theorem analytic_channel (hk : Analytic K) (b : Fin n → Bool) (hx : Function.Injective x) :
    AnalyticAt ℝ (channel K b) x := by
  unfold channel
  exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (hk n l x hx)

variable (h : Balanced A d) (hu : Tendsto u atTop atTop) (ha : Along A d u K Δ)
    (hk : Analytic K)
    (hν : IsFreeBoundaryState betaChi ν) (hw : ∀ j, LatticeWord ν (A j))

include h hu ha hk

theorem Balanced.canonical {m q : ℕ} (hm : 2 ≤ m) (he : m = q) {y : Config 2 (m+q)}
    (hi : Function.Injective y) (hz : Away y) :
    channel K (signs m q) (positions y) =
      FirstZero.Ball.weight Δ y * channel K (signs m q) y := by
  subst q
  obtain ⟨z, h₀, h₁, h₂⟩ := h m hm
  have hg : Local Δ (channel K (signs m m)) := by
    refine ⟨z, h₀, h₁, ?_⟩
    filter_upwards [h₂, near h₁, (UniqueCFT.isOpen_distinct_config _).eventually_mem h₀]
      with v hv hv' hi'
    have hb : Tendsto (fun j => FirstZero.Ball.weight (d (u j)) v)
        atTop (𝓝 (FirstZero.Ball.weight Δ v)) := by
      refine tendsto_finsetProd _ fun i _ => ?_
      exact tendsto_const_nhds.rpow (ha.1.const_mul 2) (.inl (radius_pos (hv' i)).ne')
    exact sub_eq_zero.mp (tendsto_nhds_unique
      ((ha.charge (signs m m) (injective hi')).sub (hb.mul (ha.charge _ hi'))) (hv.comp hu))
  exact hg.everywhere (fun _ hx => analytic_channel hk _ hx) hi hz

include hν hw

theorem Balanced.all_signs (hn : 4 ≤ n) (b : Fin n → Bool)
    (hx : Function.Injective x) (hz : Away x) :
    channel K b (positions x) = FirstZero.Ball.weight Δ x * channel K b x := by
  by_cases he : (plus b).length = (minus b).length
  · have hm : 2 ≤ (plus b).length := by have := count b; omega
    have hc := h.canonical hu ha hk hm he (hx.comp (bijective b).1)
      (fun i => hz (order b i))
    rw [weight_order] at hc
    rw [ha.sort hν hw b hx, ha.sort hν hw b (injective hx)]
    exact hc
  rw [ha.unbalanced hν hw he hx, ha.unbalanced hν hw he (injective hx), mul_zero]

theorem Balanced.real (hn : 4 ≤ n) (l : Fin n → Fin 2)
    (hx : Function.Injective x) (hz : Away x) :
    K n l (positions x) = FirstZero.Ball.weight Δ x * K n l x := by
  rw [ha.expand hν hw l (injective hx), ha.expand hν hw l hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h.all_signs hu ha hk hν hw hn b hx hz, mul_left_comm]

theorem Balanced.patch (hn : 4 ≤ n) (l : Fin n → Fin 2) : Local Δ (K n l) := by
  obtain ⟨z, hz⟩ := ordered_nonempty n
  have ha' : Away z := fun i e => (hz i).1.ne' (congrFun e 0)
  refine ⟨z, ordered_injective hz, ha', ?_⟩
  filter_upwards [(ordered_open n).eventually_mem hz, near ha'] with y hy hy'
  exact h.real hu ha hk hν hw hn l (ordered_injective hy) hy'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect
end
