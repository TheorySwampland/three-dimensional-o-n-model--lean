module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Across

/-! Allocate the last jump into the field to a single patch. For a mixed three-point function the path may reach the field before the double label, leaving a same-sign correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge Arrival
open scoped ENNReal

namespace Exterior

variable {V E J : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype J] [Nonempty J]
    (g : Bridge.Graph V E) {S : Finset V} {t : ℝ} (ht : 0 ≤ t) (P : J → Finset V)
    (hp : ∀ k, P k ⊆ S) (hc : ∀ i ∈ S, ∃ k, i ∈ P k)

include hp hc in
theorem field_split {r : Option V → ℝ} (hr : 0 ≤ r) (x : V) :
    ENNReal.ofReal (response (ghost g S ht) r (some x) none) ≤
      ∑ k, ENNReal.ofReal (response (ghost g (P k) ht) r (some x) none) := by
  let F (_ : Option V) (q : Option V → ℝ) := ENNReal.ofReal (q none)
  have he (U : Finset V) :
      ENNReal.ofReal (response (ghost g U ht) r (some x) none) =
        enter (ghost g U ht) r (some x) (· = none) F := by
    rw [← Loss.end_mass _ hr]
    apply le_antisymm
    · refine enter_mono _ hr ?_
      rintro _ rfl q hq _ _
      rw [response_self _ hq]
    · refine enter_mono _ hr ?_
      rintro _ rfl q hq _ _
      rw [response_self _ hq]
  simp_rw [he,enter]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_le_tsum fun w => ?_
  have hk : ∃ k, ∀ y : V, w.val.1.getLast? = some (some y) → y ∈ S → y ∈ P k := by
    by_cases h : ∃ y ∈ S, w.val.1.getLast? = some (some y)
    · obtain ⟨y,hy,hm⟩ := h
      obtain ⟨k,hk⟩ := hc y hy
      exact ⟨k,fun _ h' _ => Option.some.inj (Option.some.inj (hm.symm.trans h')) ▸ hk⟩
    exact ⟨Classical.arbitrary J,fun y hm hy => (h ⟨y,hy,hm⟩).elim⟩
  obtain ⟨k,hk⟩ := hk
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k))
  exact compare g ht (hp k) hr (F := F w.val.2) (measurable_pi_apply none).ennreal_ofReal
    (fun i hi => w.property.2.1 i hi) (fun y h _ => hk y h)

include hp hc in
theorem mixed_split (x v : V) :
    four (ghost g S ht) (some v) none (some x) (some x) 1 ≤
      (∑ k, four (ghost g (P k) ht) (some v) none (some x) (some x) 1) +
      four (ghost g S ht) none none (some x) (some x) 1 *
        response (ghost g S ht) 1 (some v) none := by
  let G (U : Finset V) := ghost g U ht
  let A (i : Option V) := i = none ∨ i = some x
  let F (U : Finset V) (j : Option V) (r : Option V → ℝ) :=
    ENNReal.ofReal (four (G U) j none (some x) (some x) r)
  let H (j : Option V) (r : Option V → ℝ) :=
    ENNReal.ofReal (response (G S) r j none)
  let d := ENNReal.ofReal (four (G S) none none (some x) (some x) 1)
  have h₀ : (0 : Option V → ℝ) ≤ 1 := zero_le_one
  have hm (U j) : Measurable (F U j) := (four_continuous ..).measurable.ennreal_ofReal
  have hH (j) : Measurable (H j) := (continuous_response ..).measurable.ennreal_ofReal
  have hx : A (some x) := .inr rfl
  have he (U) : ENNReal.ofReal (four (G U) (some v) none (some x) (some x) 1) =
      enter (G U) 1 (some v) A (F U) := (four_rejoin _ h₀ hx hx).symm
  have hd : ENNReal.ofReal (response (G S) 1 (some v) none) =
      enter (G S) 1 (some v) A H :=
    (terminal_visit _ h₀ (some v) (show A none from .inl rfl)).symm.trans (visit_self _ h₀)
  have h₁ := four_nonneg (G S) none none (some x) (some x) 1
  have h₂ := response_nonneg (G S) 1 (some v) none
  have h₃ (k : J) (_ : k ∈ Finset.univ) := four_nonneg (G (P k)) (some v) none (some x) (some x) 1
  apply (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (Finset.sum_nonneg h₃) (mul_nonneg h₁ h₂))).mp
  rw [ENNReal.ofReal_add (Finset.sum_nonneg h₃) (mul_nonneg h₁ h₂),ENNReal.ofReal_mul h₁,
    ENNReal.ofReal_sum_of_nonneg h₃,hd]
  rw [he S]
  simp_rw [he]
  change enter (G S) 1 (some v) A (F S) ≤ _ + d * enter (G S) 1 (some v) A H
  rw [← enter_mul (G S) d hH]
  unfold enter
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    ← Summable.tsum_add (CompleteLattice.summable) (CompleteLattice.summable)]
  refine tsum_le_tsum fun p => ?_
  rcases p.property.1 with hj|hj
  · refine le_trans ?_ (le_add_of_nonneg_left zero_le)
    refine arrival_mono _ h₀ fun l hr hr' hu => ?_
    have hn : l 0 none = 1 := hu none (fun h => p.property.2.1 _ h (.inl rfl))
    simp only [H,F,hj,response_self _ hr,hn,ENNReal.ofReal_one,mul_one]
    exact ENNReal.ofReal_le_ofReal (Sector.residual_mono (G S) hr' _ _)
  refine le_trans ?_ (le_add_of_nonneg_right zero_le)
  refine le_trans ?_ (Finset.sum_le_sum fun k _ =>
    compare g ht (hp k) h₀ (hm (P k) p.val.2)
      (fun i hi h => p.property.2.1 i hi (.inl h))
      (fun _ _ h => (Option.some_ne_none x (hj.symm.trans h)).elim))
  rw [← arrival_sum (G S) Finset.univ 1 (some v) p.val.2 p.val.1
    (F := fun k l => F (P k) p.val.2 (l 0)) (fun k => (hm (P k) _).comp (measurable_pi_apply 0))]
  refine arrival_mono _ h₀ fun l hr _ hu => ?_
  have hn : l 0 (some x) = 1 := hu _ (fun h => p.property.2.1 _ h (.inr rfl))
  simp only [hj,F,at_center _ hr,hn,one_mul]
  exact field_split g ht P hp hc hr x

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
