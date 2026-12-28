module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Shift.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Orbit
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! A shift needs only two marked endpoints. Their common row
gives the scale identity on the realizing sequence. The normalizing
factor at the target is read on that same sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Filter MeasureTheory
open Return (Family Schedule middle normalized rateAt rateAt_limit axisField axisField_eq)
open FirstZero.Return (Tail shift_up shift_down)
open FirstZero.Orbit (Cycle)
open Reheat (profile)
open Infrared (zoom spatial)
open scoped Topology

variable {D c r : ℝ} {s : Schedule D} {F : Tail → FieldLaw 2} {E : Set ℕ}
    {U V : Tail} {q : Cycle}

theorem normal_limit (hF : Family s F) (hc : 0 < c) (hd : Axis s E c) (hu : E ∈ U.val) :
    Tendsto s.axis (U.val : Filter ℕ) (𝓝 (normalized (F U))) := by
  refine hF.pass_on U (p := fun _ => True) (Eventually.of_forall fun _ => trivial) ?_
  intro a ha _ hl
  have ht := rateAt_limit (b := s.b ∘ a) (v := s.u ∘ a) (s.grows.comp ha) hl zero_lt_one
    (Eventually.of_forall fun _ => (one_mul _).symm)
  exact tendsto_map_smul hl.1 (ht.sqrt.inv₀
    (Real.sqrt_pos.mpr (hc.trans_le (profile_one hF hd hu))).ne')

theorem shift (hF : Family s F) (hc : 0 < c) (hd : Axis s E c)
    (hu : E ∈ U.val) (hw : E ∈ V.val) (hr : 0 < r) {v : ℕ → ℕ}
    (hv : V.val = U.val.map v)
    (he : ∀ᶠ k in (U.val : Filter ℕ), s.b (v k) = s.b k ∧
      (2:ℝ)^(s.u (v k)) = r * 2^(s.u k)) :
    0 < profile (F U) r ∧ zoom (F U) (profile (F U)) r = normalized (F V) := by
  have hp := profile_pos hF hc hd hu hr
  refine ⟨hp,?_⟩
  have hh := normal_limit hF hc hd hw
  rw [hv,Ultrafilter.coe_map,tendsto_map'_iff] at hh
  have := OrderedPhase.fieldLaw_t2Space 2
  refine tendsto_nhds_unique (f := s.axis ∘ v) ?_ hh
  refine hF.pass_on U he ?_
  intro a ha hm hl
  have ht := rateAt_limit (b := s.b ∘ a) (v := s.u ∘ v ∘ a) (s.grows.comp ha) hl hr
    (hm.mono fun _ hi => hi.2)
  have hlim := tendsto_map_smul (Reheat.precomp_limit hl (spatial r)).1
    (ht.sqrt.inv₀ (Real.sqrt_pos.mpr hp).ne')
  refine hlim.congr' ?_
  filter_upwards [hm] with i hi
  change zoom (row (s.b (a i)) (s.u (a i))) (fun _ =>
    rateAt (s.b (a i)) (s.u (a i)) (s.u (v (a i)))) r =
    axisField (s.b (v (a i))) (s.u (v (a i)))
  rw [hi.1,axisField_eq _ _ _ hr hi.2]

theorem up (hF : Family s F) (hE : E ⊆ middle) (hc : 0 < c) (hd : Axis s E c)
    (he : E ∈ q.main.val) (d : ℕ) (hu : E ∈ (q.up d).val) :
    0 < profile (F q.main) (2^d) ∧
    zoom (F q.main) (profile (F q.main)) (2^d) = normalized (F (q.up d)) := by
  refine shift hF hc hd he hu (by positivity) (v := fun k => k+d) (shift_up d q.main) ?_
  have hm : ∀ᶠ k in (q.main.val : Filter ℕ), k ∈ E := he
  filter_upwards [hm,(s.moves d).filter_mono q.main.property] with k hk hs
  obtain ⟨hb,ha,_⟩ := hs (hE hk)
  exact ⟨hb,by rw [ha,pow_add,mul_comm]⟩

theorem down (hF : Family s F) (hE : E ⊆ middle) (hc : 0 < c) (hd : Axis s E c)
    (he : E ∈ q.main.val) (d : ℕ) (hu : E ∈ (q.down d).val) :
    0 < profile (F q.main) ((2^d)⁻¹) ∧
    zoom (F q.main) (profile (F q.main)) ((2^d)⁻¹) = normalized (F (q.down d)) := by
  refine shift hF hc hd he hu (by positivity) (v := fun k => k-d) (shift_down d q.main) ?_
  have hm : ∀ᶠ k in (q.main.val : Filter ℕ), k ∈ E := he
  filter_upwards [hm,(s.moves d).filter_mono q.main.property] with k hk hs
  obtain ⟨_,_,hb,ha⟩ := hs (hE hk)
  exact ⟨hb, by rw [← ha,pow_add,mul_comm (2^(s.u (k-d)) : ℝ),inv_mul_cancel_left₀ (by positivity)]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
