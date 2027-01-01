module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Slide

/-! The displaced words converge under the true magnetic functional.
Injective configurations remain injective eventually. A collision
is carried to an exact collision at every parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Slide

open Filter Finset Network Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress (magneticExtension magneticExtension_spin)
open Letter.Period.Magnetic.Short (locations units)
open scoped Classical Topology

variable (z w : Atlas.Space) {K : Kernel 2} {δ : ℝ}

theorem converges (x : Point 2) :
    Tendsto (fun t => point z w t x) (𝓝[≠] 0) (𝓝 x) := by
  by_cases h : x ∈ Atlas.openDomain z w
  · simp only [point,ite_eq_left h]
    exact tendsto_const_nhds
  simp only [point,ite_eq_right h]
  exact translated x

theorem injective {n : ℕ} {x : Fin n → Point 2} (hx : Function.Injective x) :
    ∀ᶠ t in 𝓝[≠] 0, Function.Injective (point z w t ∘ x) := by
  have hh : ∀ᶠ t in 𝓝[≠] 0, ∀ i j, x i = x j ∨ point z w t (x i) - point z w t (x j) ≠ 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : x i = x j
    · exact .of_forall fun _ => Or.inl h
    exact (((converges z w (x i)).sub (converges z w (x j))).eventually_ne
      (sub_ne_zero.mpr h)).mono fun _ ht => Or.inr ht
  filter_upwards [hh] with t ht i j hij
  exact hx ((ht i j).resolve_right fun h => h (sub_eq_zero.mpr hij))

theorem charges (v : Family) (t : Point 2) :
    units (fun a => a^δ) (moved z w t v) = units (fun a => a^δ) v := by
  refine prod_congr rfl fun i _ => ?_
  change (v.2 i).pin.2.1.val^δ = (v.2 i).first^δ
  cases v.2 i <;> rfl

theorem limit_word (h : (magneticExtension K).IsConformal (fun _ => δ)) (v : Family) :
    Tendsto (fun t => Grade.law K δ (act z w t (word ℝ v)))
      (𝓝[≠] 0) (𝓝 (Grade.law K δ (word ℝ v))) := by
  let x := locations v
  let l := fun i => (v.2 i).pin.2.2
  have he (t) : Grade.law K δ (act z w t (word ℝ v)) =
      if Function.Injective (point z w t ∘ x)
      then units (fun a => a^δ) v * K v.1 l (point z w t ∘ x) else 0 := by
    rw [word_act]
    change moment (Grade.law K δ) (moved z w t v) = _
    rw [Grade.law_entry h,charges]
    rfl
  change Tendsto _ _ (𝓝 (moment (Grade.law K δ) v))
  rw [Grade.law_entry h]
  by_cases hx : Function.Injective x
  · rw [ite_eq_left hx]
    have hi := injective z w hx
    have ht : Tendsto (fun t => point z w t ∘ x) (𝓝[≠] 0) (𝓝 x) :=
      tendsto_pi_nhds.mpr fun i => converges z w (x i)
    have hc := (h.smooth v.1 (.inl ∘ l)).continuousOn
    rw [magneticExtension_spin] at hc
    have hh := (hc x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hi⟩)
    refine (tendsto_const_nhds.mul hh).congr' ?_
    filter_upwards [hi] with t h' using (he t).trans (ite_eq_left h') |>.symm
  rw [ite_eq_right hx]
  refine tendsto_const_nhds.congr fun t => ?_
  rw [he,ite_eq_right (show ¬Function.Injective (point z w t ∘ x) from
    fun ht => hx (Function.Injective.of_comp ht))]

theorem limit (h : (magneticExtension K).IsConformal (fun _ => δ)) (x : Space ℝ) :
    Tendsto (fun t => Grade.law K δ (act z w t x)) (𝓝[≠] 0) (𝓝 (Grade.law K δ x)) := by
  induction x using word_induction with
  | h v _ => exact limit_word z w h v
  | ha a b ha hb => simp only [map_add]; exact ha.add hb
  | hs r y hy => simp only [map_smul]; exact tendsto_const_nhds.smul hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Slide
end
