module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse.Descent

/-! At each retained order a local inversion identity for the ordered
balanced word extends to every channel. Descent can then proceed
without any new tests at lower orders. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation Reflect
open FirstZero.Ball (Analytic Away)
open UniqueCFT.Kelvin (positions)
open UniqueCFT.Tube (ordered_nonempty ordered_injective ordered_open)
open Stress.Fusion.Charge (signs)
open scoped Topology

variable {ν : State} {n m : ℕ} {K : Kernel 2} {Δ : ℝ}
    {A : ℕ → Kernel 2} {d : ℕ → ℝ} {u : ℕ → ℕ}

private theorem sorted {p q : ℕ} (hp : p = m) (hq : q = m) (hk : Analytic K)
    (h : Local Δ (channel K (signs m m))) {y : Config 2 (p+q)}
    (hi : Function.Injective y) (hz : Away y) :
    channel K (signs p q) (positions y) =
      FirstZero.Ball.weight Δ y * channel K (signs p q) y := by
  subst p q
  exact h.everywhere (fun _ hi => analytic_channel hk _ hi) hi hz

variable (hν : IsFreeBoundaryState betaChi ν) (hw : ∀ j, LatticeWord ν (A j))
    (ha : Along A d u K Δ)

include hν hw ha

theorem inverts (hk : Analytic K) (h : Local Δ (channel K (signs m m))) :
    Inverts K Δ (m+m) := by
  intro b x hx hz
  by_cases he : (plus b).length = (minus b).length
  · have hm := count b
    have hc := sorted (p := (plus b).length) (q := (minus b).length) (by omega) (by omega)
      hk h (hx.comp (bijective b).1) (fun i => hz (order b i))
    rw [weight_order] at hc
    rw [ha.sort hν hw b hx, ha.sort hν hw b (injective hx)]
    exact hc
  rw [ha.unbalanced hν hw he hx, ha.unbalanced hν hw he (injective hx), mul_zero]

theorem Inverts.real (h : Inverts K Δ n) (l : Fin n → Fin 2) (x : Config 2 n)
    (hi : Function.Injective x) (hz : Away x) :
    K n l (positions x) = FirstZero.Ball.weight Δ x * K n l x := by
  rw [ha.expand hν hw l (injective hi), ha.expand hν hw l hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h b x hi hz, mul_left_comm]

theorem Inverts.local (h : Inverts K Δ n) (l : Fin n → Fin 2) : Local Δ (K n l) := by
  obtain ⟨z, hz⟩ := ordered_nonempty n
  have hc : Away z := fun i e => (hz i).1.ne' (congrFun e 0)
  refine ⟨z, ordered_injective hz, hc, ?_⟩
  filter_upwards [(ordered_open n).eventually_mem hz, near hc] with y hy hy'
  exact h.real hν hw ha l y (ordered_injective hy) hy'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse
