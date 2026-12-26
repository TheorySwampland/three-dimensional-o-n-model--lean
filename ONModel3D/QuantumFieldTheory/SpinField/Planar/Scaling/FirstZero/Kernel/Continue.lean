module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Continue.Analytic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Integral
import UniqueCFT.Field.AnalyticGeometry
import Mathlib.Analysis.Analytic.Uniqueness

/-! A configuration avoiding the pole is obtained by translating one
extra insertion to the origin. The resulting preconnected locus carries
the inversion identity from one nonempty open patch to every point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical.Interaction Filter QFTInfra.Foundation
open UniqueCFT.Kelvin (positions)
open scoped Topology

private theorem preconnected_away (n : ℕ) :
    IsPreconnected {x : Config 2 n | Function.Injective x ∧ Away x} := by
  let p (z : Config 2 (n+1)) : Config 2 n := fun i => z i.succ - z 0
  have hc : Continuous p :=
    continuous_pi fun i => (continuous_apply i.succ).sub (continuous_apply 0)
  have he : p '' {z | Function.Injective z} =
      {x : Config 2 n | Function.Injective x ∧ Away x} := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨fun i j hij => (Fin.succ_injective n) (hz (sub_left_inj.mp hij)), ?_⟩
      exact fun i => sub_ne_zero.mpr (hz.ne (Fin.succ_ne_zero i))
    · rintro ⟨hi,hz⟩
      refine ⟨Fin.cons (0 : Point 2) x, Fin.cons_injective_iff.mpr ⟨?_,hi⟩, ?_⟩
      · rintro ⟨i,hi⟩
        exact hz i hi
      · funext i
        simp [p]
  rw [← he]
  exact (UniqueCFT.isPreconnected_distinct_config (n+1)).image p hc.continuousOn

variable {K : Kernel 2} {V : Set (Point 2)}

private theorem local_config (ho : IsOpen V) (hne : V.Nonempty) (n : ℕ) :
    ∃ x : Config 2 n, Function.Injective x ∧ (∀ i, x i ∈ V) := by
  obtain ⟨v,hv⟩ := hne
  let e := Set.Infinite.natEmbedding V (infinite_of_mem_nhds v (ho.mem_nhds hv))
  exact ⟨fun i => (e i.val).val, Subtype.val_injective.comp
    (e.injective.comp Fin.val_injective), fun i => (e i.val).property⟩

theorem continue_pull (ha : Analytic K) (ho : IsOpen V) (hne : V.Nonempty) (hz : 0 ∉ V)
    {δ : ℝ} (he : ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n),
      Function.Injective x → (∀ i, x i ∈ V) → K n l x = pull δ (K n l) x)
    (hs : Similar K δ) : Conformal K δ := by
  intro n l x hx
  refine ⟨hs n l x hx, fun h₀ => ?_⟩
  let U := {y : Config 2 n | Function.Injective y ∧ Away y}
  have hk : AnalyticOnNhd ℝ (K n l) U := fun y hy => ha n l y hy.1
  have hp : AnalyticOnNhd ℝ (pull δ (K n l)) U :=
    fun _ hy => pull_analytic ha δ l hy.1 hy.2
  obtain ⟨z,hi,hv⟩ := local_config ho hne n
  have hu : z ∈ U := ⟨hi,fun i e => hz (e ▸ hv i)⟩
  have hg : K n l =ᶠ[𝓝 z] pull δ (K n l) := by
    have hl : ∀ᶠ y in 𝓝 z, ∀ i, y i ∈ V :=
      eventually_all.mpr fun i =>
        ((continuous_apply i).tendsto z).eventually (ho.eventually_mem (hv i))
    filter_upwards [(UniqueCFT.isOpen_distinct_config n).eventually_mem hi,hl] with y hy hy'
    exact he n l y hy hy'
  have ht := hk.eqOn_of_preconnected_of_eventuallyEq hp (preconnected_away n) hu hg
    (show x ∈ U from ⟨hx,h₀⟩)
  change K n l (positions x) = weight δ x * K n l x
  rw [ht,pull,← mul_assoc,mul_comm (weight δ x),weight_cancel δ h₀,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
