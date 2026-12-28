module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Four

/-! The connected four-point function in a single heated limit.
The normalized response is taken only after establishing the joint
limit and resolving the positive outer denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Critical.Interaction (radius)
open Reheat (kernel profile)
open scoped Topology

/-- Centering is a product of the two vector two-point readings. -/
def connected (P : FieldLaw 2) (r s : Spacing) (u : Shape) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2, Component.limit P (colors i j) (table r s u)) -
    kernel P (r.val • (u.1.1 - u.1.2)) * kernel P (s.val • (u.2.1 - u.2.2))

def normalized (P : FieldLaw 2) (r s : Spacing) (u : Shape) : ℝ :=
  connected P r s u / profile P (s.val * separation u)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
  {β : ℕ → ℝ} {P : FieldLaw 2} {r s : Spacing} {u : Shape}

theorem inner_ne (hi : Function.Injective (table r s u)) : u.1.1 ≠ u.1.2 := by
  intro he
  exact absurd (hi (show table r s u 0 = table r s u 1 by simp [table, he])) (by decide)

theorem outer_ne (hi : Function.Injective (table r s u)) : u.2.1 ≠ u.2.2 := by
  intro he
  exact absurd (hi (show table r s u 2 = table r s u 3 by simp [table, he])) (by decide)

theorem tendsto_value (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (XY.freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (hi : Function.Injective (table r s u)) {v : ℕ → Shape} (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun k => value (XY.freeState (β k)) (probeUnit ν S p) (a k) r s (v k))
      atTop (𝓝 (connected P r s u)) := by
  have hx := row_limit ha r s hv
  have hm (i j : Fin 2) := Component.moving (x := fun k => row (a k) r s (v k))
    hν hS hp hb ha h (colors i j) hi hx
  have h₁ := tendsto_external hν hS hp ha hb h r (inner_ne hi) hv.fst_nhds
  have h₂ := tendsto_external hν hS hp ha hb h s (outer_ne hi) hv.snd_nhds
  simp_rw [value_eq]
  exact (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hm i j).sub (h₁.mul h₂)

theorem value_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (XY.freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (hi : Function.Injective (table r s u)) :
    Tendsto (fun j : ℕ × Shape =>
      value (XY.freeState (β j.1)) (probeUnit ν S p) (a j.1) r s j.2)
      (atTop ×ˢ 𝓝 u) (𝓝 (connected P r s u)) := by
  refine tendsto_iff_seq_tendsto.mpr fun w hw => ?_
  let k (n : ℕ) := (w n).1
  have hk : Tendsto k atTop atTop := tendsto_fst.comp hw
  have hl : HasFieldLimit atTop (fun i => law (XY.freeState (β (k i))) S
      (probeUnit ν S p) (a (k i))) P := by
    refine ⟨h.1.comp hk, fun n f => ?_⟩
    obtain ⟨hi,hj,ht⟩ := h.2 n f
    exact ⟨hi,fun i => hj (k i),ht.comp hk⟩
  exact tendsto_value (β := β ∘ k) (a := a ∘ k) hν hS hp (ha.comp hk)
    (hk.eventually hb) hl hi (tendsto_snd.comp hw)

/-- Both point limits required by the magnetic representation follow
from the joint field limit on the separated test geometry. -/
theorem magnetic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (XY.freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (hr : ∀ x : Point 2, x ≠ 0 → kernel P x = profile P (radius x))
    (hg : Relative (profile P)) {H A : Infrared.Dipole} (hA : Separated A)
    (hi : ∀ u ∈ region H A, Function.Injective (table r s u)) :
    Magnetic (fun k => XY.freeState (β k)) (probeUnit ν S p) a r s H A
      (profile P) (normalized P r s) := by
  have hm := fun u hu => external_limit hν hS hp ha hb h hr s (outer_ne (hi u hu))
  refine ⟨hm, fun u hu => ?_⟩
  have hpos := hA.positive hg s hu
  refine ((value_limit hν hS hp ha hb h (hi u hu)).div (hm u hu) hpos.ne').congr' ?_
  filter_upwards [(hm u hu).eventually_const_lt hpos] with j hj
  rw [Pi.div_apply, factor _ _ _ r _ _ hj.ne', mul_div_cancel_left₀ _ hj.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel
