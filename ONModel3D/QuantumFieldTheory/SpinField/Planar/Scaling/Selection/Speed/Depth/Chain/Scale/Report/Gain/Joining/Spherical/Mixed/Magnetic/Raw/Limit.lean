module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Limit

/-! Transport the missing pole by a vanishing displacement. Separated moments converge by continuity and collisions persist pointwise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw

open Filter Finset Network Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress (magneticExtension magneticExtension_spin)
open Letter.Period.Magnetic.Short (locations units)
open scoped Classical Topology

open Slide (point act moved word_act)

variable (z w : Atlas.Space) {K : Kernel 2} {δ : ℝ}

theorem limit_word (hex : Spherical.Moment.Exchangeable K)
    (h : ∀ n l, ContinuousOn (K n l) {x | Function.Injective x}) (v : Family) :
    Tendsto (fun t => Grade.law K δ (act z w t (word ℝ v)))
      (𝓝[≠] 0) (𝓝 (Grade.law K δ (word ℝ v))) := by
  let x := locations v
  let l := fun i => (v.2 i).pin.2.2
  have he (t) : Grade.law K δ (act z w t (word ℝ v)) =
      if Function.Injective (Slide.point z w t ∘ x)
      then units (fun a => a^δ) v * K v.1 l (Slide.point z w t ∘ x) else 0 := by
    rw [word_act]
    change moment (Grade.law K δ) (moved z w t v) = _
    rw [Grade.Raw.law_entry hex,Slide.charges]
    rfl
  change Tendsto _ _ (𝓝 (moment (Grade.law K δ) v))
  rw [Grade.Raw.law_entry hex]
  by_cases hx : Function.Injective x
  · rw [ite_eq_left hx]
    have hi := Slide.injective z w hx
    have ht : Tendsto (fun t => Slide.point z w t ∘ x) (𝓝[≠] 0) (𝓝 x) :=
      tendsto_pi_nhds.mpr fun i => Slide.converges z w (x i)
    have hc := h v.1 l
    have hh := (hc x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hi⟩)
    refine (tendsto_const_nhds.mul hh).congr' ?_
    filter_upwards [hi] with t h' using (he t).trans (ite_eq_left h') |>.symm
  rw [ite_eq_right hx]
  refine tendsto_const_nhds.congr fun t => ?_
  rw [he,ite_eq_right (show ¬Function.Injective (Slide.point z w t ∘ x) from
    fun ht => hx (Function.Injective.of_comp ht))]

theorem limit (hex : Spherical.Moment.Exchangeable K)
    (h : ∀ n l, ContinuousOn (K n l) {x | Function.Injective x}) (x : Space ℝ) :
    Tendsto (fun t => Grade.law K δ (act z w t x)) (𝓝[≠] 0) (𝓝 (Grade.law K δ x)) := by
  induction x using word_induction with
  | h v _ => exact limit_word z w hex h v
  | ha a b ha hb => simp only [map_add]; exact ha.add hb
  | hs r y hy => simp only [map_smul]; exact tendsto_const_nhds.smul hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw
end
