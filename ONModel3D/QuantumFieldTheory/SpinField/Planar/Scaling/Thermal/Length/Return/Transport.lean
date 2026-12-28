module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Scale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Family
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! The normalized field at a shifted index is the physical dilation
of the original field. The ratio is computed from the two-point
profile of the same limit, with no scale invariance assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Filter MeasureTheory
open FirstZero.Return (Tail)
open Reheat (profile)
open Infrared (zoom spatial)
open scoped Topology

variable {D c r : ℝ} {s : Schedule D} {F : Tail → FieldLaw 2} {U V : Tail}

def normalized (P : FieldLaw 2) : FieldLaw 2 :=
  P.map (fun ω => (Real.sqrt (profile P 1))⁻¹ • ω)

def Schedule.axis (s : Schedule D) (k : ℕ) := axisField (s.b k) (s.u k)

theorem Family.profile_one (h : Family s F) (hd : Density D c) (U : Tail) :
    c ≤ profile (F U) 1 := by
  obtain ⟨a,ha,_,hl⟩ := h.realize (U := U) (E := Set.univ) Filter.univ_mem
  have ht := rateAt_limit (b := s.b ∘ a) (v := s.u ∘ a) (s.grows.comp ha) hl zero_lt_one
    (Eventually.of_forall fun _ => (one_mul _).symm)
  exact ge_of_tendsto' ht fun k => rateAt_one hd (s.window (a k))

theorem Family.normal_limit (h : Family s F) (hc : 0 < c) (hd : Density D c) (U : Tail) :
    Tendsto s.axis (U.val : Filter ℕ) (𝓝 (normalized (F U))) := by
  refine h.pass_on U (p := fun _ => True) (Eventually.of_forall fun _ => trivial) ?_
  intro a ha _ hl
  have ht := rateAt_limit (b := s.b ∘ a) (v := s.u ∘ a) (s.grows.comp ha) hl zero_lt_one
    (Eventually.of_forall fun _ => (one_mul _).symm)
  exact tendsto_map_smul hl.1 (ht.sqrt.inv₀ (Real.sqrt_pos.mpr
    (hc.trans_le (h.profile_one hd U))).ne')

theorem Family.continuous_profile_one (h : Family s F) : Continuous (fun U => profile (F U) 1) := by
  refine continuous_real (a := fun k => rateAt (s.b k) (s.u k) (s.u k)) fun U => ?_
  refine h.pass_on U (p := fun _ => True) (Eventually.of_forall fun _ => trivial) ?_
  intro a ha _ hl
  exact rateAt_limit (b := s.b ∘ a) (v := s.u ∘ a) (s.grows.comp ha) hl zero_lt_one
    (Eventually.of_forall fun _ => (one_mul _).symm)

theorem Family.tendsto_normalized (h : Family s F) (hc : 0 < c) (hd : Density D c)
    {ι : Type} {l : Filter ι} {v : ι → Tail} (ht : Tendsto v l (𝓝 U)) :
    HasFieldLimit l (fun i => normalized (F (v i))) (normalized (F U)) := by
  constructor
  · refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
    have hh : Continuous (fun V => ∫ ω, f ω ∂(normalized (F V)).toMeasure) :=
      continuous_real (a := fun k => ∫ ω, f ω ∂(s.axis k).toMeasure) (fun V =>
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (h.normal_limit hc hd V) f)
    exact (hh.tendsto U).comp ht
  intro n f
  refine ⟨integrable_map_smul _ _ _ ((h.limit U).2 n f).1,
    fun i => integrable_map_smul _ _ _ ((h.limit (v i)).2 n f).1, ?_⟩
  have hs := ((h.continuous_profile_one.tendsto U).comp ht).sqrt.inv₀
    (Real.sqrt_pos.mpr (hc.trans_le (h.profile_one hd U))).ne'
  simp only [normalized, mixedMoment_map_smul]
  exact (hs.pow n).mul (((h.moments n f).tendsto U).comp ht)

theorem Family.shift (h : Family s F) (hc : 0 < c) (hd : Density D c)
    (hr : 0 < r) {v : ℕ → ℕ} (hv : V.val = U.val.map v)
    (he : ∀ᶠ k in (U.val : Filter ℕ), s.b (v k) = s.b k ∧
      (2:ℝ)^(s.u (v k)) = r * 2^(s.u k)) :
    min c (c/r^3) ≤ profile (F U) r ∧ zoom (F U) (profile (F U)) r = normalized (F V) := by
  have hp : min c (c/r^3) ≤ profile (F U) r := by
    obtain ⟨a,ha,hm,hl⟩ := h.realize (U := U)
      (E := {k | s.b (v k) = s.b k ∧ (2:ℝ)^(s.u (v k)) = r * 2^(s.u k)}) he
    have ht := rateAt_limit (b := s.b ∘ a) (v := s.u ∘ v ∘ a) (s.grows.comp ha) hl hr
      (hm.mono fun _ hi => hi.2)
    refine ge_of_tendsto ht ?_
    filter_upwards [hm] with i hi
    exact rateAt_lower hd hc hr (s.window (a i))
      (by simpa only [Function.comp_apply, hi.1] using s.window (v (a i))) hi.2
  refine ⟨hp,?_⟩
  have hh := h.normal_limit hc hd V
  rw [hv, Ultrafilter.coe_map, tendsto_map'_iff] at hh
  have := OrderedPhase.fieldLaw_t2Space 2
  refine tendsto_nhds_unique (f := s.axis ∘ v) ?_ hh
  refine h.pass_on U he ?_
  intro a ha hm hl
  have ht := rateAt_limit (b := s.b ∘ a) (v := s.u ∘ v ∘ a) (s.grows.comp ha) hl hr
    (hm.mono fun _ hi => hi.2)
  have hz : 0 < profile (F U) r := (lt_min hc (by positivity)).trans_le hp
  have hlim := tendsto_map_smul (Reheat.precomp_limit hl (spatial r)).1
    (ht.sqrt.inv₀ (Real.sqrt_pos.mpr hz).ne')
  refine hlim.congr' ?_
  filter_upwards [hm] with i hi
  change zoom (row (s.b (a i)) (s.u (a i))) (fun _ =>
    rateAt (s.b (a i)) (s.u (a i)) (s.u (v (a i)))) r =
    axisField (s.b (v (a i))) (s.u (v (a i)))
  rw [hi.1, axisField_eq _ _ _ hr hi.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
