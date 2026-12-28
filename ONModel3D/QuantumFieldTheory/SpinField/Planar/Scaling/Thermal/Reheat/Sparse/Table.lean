module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse.Multiple

/-! Two variable-temperature tables may be compared using one balanced
word per degree on a locally dense set of configurations. The
unknown factor d is shared by all samples of that degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse

open Critical Critical.Interaction Collision Filter QFTInfra.Foundation
open Equator.Rigid.Reflect (channel scaled plus minus order count bijective analytic_channel)
open Stress.Fusion.Charge (signs coefficient)
open Stress.Fusion.Odd (coeff)
open FirstZero.Ball (Analytic)
open Length.Return (Active)
open scoped Topology

variable {n m : ℕ} {x : Config 2 n} {K L : Kernel 2} {A B : ℕ → Kernel 2}

structure Tracks (A : ℕ → Kernel 2) (K : Kernel 2) : Prop where
  rows : ∀ᶠ i in atTop, ∃ (ν : State) (r : ℝ) (f : Point 2 → Site),
    Active ν ∧ A i = scaled ν r f
  point : ∀ n : ℕ, ∀ (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
    Tendsto (fun i => A i n l x) atTop (𝓝 (K n l x))

namespace Tracks

variable (h : Tracks A K)
include h

theorem limit (b : Fin n → Bool) (hx : Function.Injective x) :
    Tendsto (fun j => channel (A j) b x) atTop (𝓝 (channel K b x)) :=
  tendsto_finsetSum _ fun l _ => (h.point n l x hx).const_mul (coefficient b l)

theorem real (l : Fin n → Fin 2) (hx : Function.Injective x) :
    K n l x = ∑ b : Fin n → Bool, (coeff l b).re * channel K b x := by
  refine tendsto_nhds_unique_of_eventuallyEq (h.point n l x hx)
    (tendsto_finsetSum _ fun b _ => (h.limit b hx).const_mul (coeff l b).re) ?_
  filter_upwards [h.rows] with i hi
  obtain ⟨ν,r,f,hν,he⟩ := hi
  simp only [he]
  exact expand hν r f l x

theorem ordered (b : Fin n → Bool) (hx : Function.Injective x) :
    channel K b x = channel K (signs (plus b).length (minus b).length) (x ∘ order b) := by
  refine tendsto_nhds_unique_of_eventuallyEq (h.limit b hx)
    (h.limit _ (hx.comp (bijective b).1)) ?_
  filter_upwards [h.rows] with i hi
  obtain ⟨ν,r,f,hν,he⟩ := hi
  simp only [he]
  exact sort hν r f b x

theorem zero {b : Fin n → Bool} (hb : (plus b).length ≠ (minus b).length)
    (hx : Function.Injective x) : channel K b x = 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq (h.limit b hx) tendsto_const_nhds ?_
  filter_upwards [h.rows] with i hi
  obtain ⟨ν,r,f,hν,he⟩ := hi
  simp only [he]
  exact unbalanced hν r f hb x

end Tracks

def Patch (W : Set (Config 2 (m+m))) : Prop :=
  (∀ z ∈ W, Function.Injective z) ∧ ∃ x : Config 2 (m+m), Function.Injective x ∧ closure W ∈ 𝓝 x

def Read (K L : Kernel 2) (m : ℕ) (d : ℝ) : Prop :=
  ∃ W : Set (Config 2 (m+m)), Patch W ∧
    ∀ z ∈ W, channel K (signs m m) z = d * channel L (signs m m) z

variable {d : ℝ} (h : Read K L m d) (hk : Analytic K) (hl : Analytic L)

include h hk hl

theorem Read.canonical {p q : ℕ} (hp : p = m) (hq : q = m)
    {y : Config 2 (p+q)} (hi : Function.Injective y) :
    channel K (signs p q) y = d * channel L (signs p q) y := by
  subst p q
  let U := {z : Config 2 (m+m) | Function.Injective z}
  have ho : IsOpen U := UniqueCFT.isOpen_distinct_config _
  have h₁ : AnalyticOnNhd ℝ (channel K (signs m m)) U :=
    fun _ hz => analytic_channel hk _ hz
  have h₂ : AnalyticOnNhd ℝ (fun z => d * channel L (signs m m) z) U :=
    fun _ hz => analyticAt_const.mul (analytic_channel hl _ hz)
  obtain ⟨W,⟨_,x,hx,hc⟩,hw⟩ := h
  refine h₁.eqOn_of_preconnected_of_eventuallyEq h₂
    (UniqueCFT.isPreconnected_distinct_config _) hx ?_ hi
  filter_upwards [hc,ho.eventually_mem hx] with z hz hzi
  have := mem_closure_iff_nhdsWithin_neBot.mp hz
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[W] z)
    ((h₁ _ hzi).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((h₂ _ hzi).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw'
  exact hw w hw'

variable (ha : Tracks A K) (hb : Tracks B L)

include ha hb

theorem Read.all_signs (b : Fin (m+m) → Bool) {x : Config 2 (m+m)} (hx : Function.Injective x) :
    channel K b x = d * channel L b x := by
  by_cases he : (plus b).length = (minus b).length
  · have hm := count b
    rw [ha.ordered b hx,hb.ordered b hx]
    exact h.canonical hk hl (by omega) (by omega) (hx.comp (bijective b).1)
  rw [ha.zero he hx,hb.zero he hx,mul_zero]

theorem Read.multiple : Multiple K L (m+m) d := by
  intro l x hx
  rw [ha.real l hx,hb.real l hx,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [h.all_signs hk hl ha hb b hx,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse
end
