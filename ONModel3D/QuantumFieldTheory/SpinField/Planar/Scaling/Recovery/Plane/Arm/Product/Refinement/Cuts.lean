module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Refinement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cyclic

/-! The equality of physical cut operators determines the conditional
measure class and transports the very same magnetic support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory
open scoped Classical

variable {I C X I' C' X' : Type*} [MeasurableSpace C] [MeasurableSpace X]
  [MeasurableSpace C'] [MeasurableSpace X']
  {q : Chart I C X} {q' : Chart I' C' X'} {J : I → Set I'}

variable [Fintype I] [Fintype I']
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Ω : H} {j : E →ₗᵢ[ℂ] H}

namespace Records

variable (r : Records q q' J) (e : Coordinates q Ω j) (e' : Coordinates q' Ω j)

def Agrees : Prop :=
  ∀ (f : C × (I → X) → ℂ) (hf : Measurable f) (hb : ∃ K : ℝ, ∀ z, ‖f z‖ ≤ K),
    e.U.conjStarAlgEquiv (multiplier q.law f hf hb) =
      e'.U.conjStarAlgEquiv
        (multiplier q'.law (f ∘ r.map) (hf.comp r.measurable_map)
          (by obtain ⟨K,hK⟩ := hb; exact ⟨K, fun z => hK (r.map z)⟩))

def Cuts : Prop :=
  ∀ S (hs : MeasurableSet S),
    e.U.conjStarAlgEquiv (cut q.law S hs) =
      e'.U.conjStarAlgEquiv (cut q'.law (r.map ⁻¹' S) (r.measurable_map hs))

theorem ac_of_cuts (h : r.Cuts e e') : q'.law.map r.map ≪ q.law := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hz => ?_
  rw [Measure.map_apply r.measurable_map hs, ← cut_null _ _ (r.measurable_map hs)]
  refine e'.U.conjStarAlgEquiv.injective ((h s hs).symm.trans ?_)
  rw [(cut_null q.law s hs).mpr hz, map_zero, map_zero]

omit [CompleteSpace H] in
private theorem fixed_iff (v : q.space) :
    cut q.law q.event q.measurable v = v ↔ e.U v ∈ Set.range j := by
  rw [e.support]
  constructor
  · intro h
    have ha := cut_ae q.law q.event q.measurable v
    rw [h] at ha
    filter_upwards [ha] with z hz hn
    exact hz.trans (Set.indicator_of_notMem hn _)
  · intro h
    apply Lp.ext
    filter_upwards [h, cut_ae q.law q.event q.measurable v] with z hz hu
    rw [hu]
    by_cases he : z ∈ q.event
    · exact Set.indicator_of_mem he _
    · exact (Set.indicator_of_notMem he _).trans (hz he).symm

theorem event_of_cuts (h : r.Cuts e e') :
    ∀ᵐ z ∂q'.law, z ∈ q'.event ↔ r.map z ∈ q.event := by
  let A := r.map ⁻¹' q.event
  have ha : MeasurableSet A := r.measurable_map q.measurable
  have hf (v : q'.space) :
      cut q'.law A ha v = v ↔ cut q'.law q'.event q'.measurable v = v := by
    have hh := DFunLike.congr_fun (h q.event q.measurable) (e'.U v)
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e'.U.symm_apply_apply] at hh
    rw [fixed_iff e' v, ← e'.U.injective.eq_iff, ← hh]
    conv_lhs => rhs; rw [← e.U.apply_symm_apply (e'.U v)]
    rw [e.U.injective.eq_iff, fixed_iff e, e.U.apply_symm_apply]
  let v : q'.space := Lp.const 2 q'.law 1
  have hv : ⇑v =ᵐ[q'.law] fun _ => 1 := Lp.coeFn_const _ _ _
  have hcut (S T : Set (C' × (I' → X'))) (hs : MeasurableSet S) (ht : MeasurableSet T)
      (hi : ∀ w, cut q'.law S hs w = w → cut q'.law T ht w = w) :
      ∀ᵐ z ∂q'.law, z ∈ S → z ∈ T := by
    have he : cut q'.law S hs * cut q'.law S hs = cut q'.law S hs := by
      simpa only [Set.inter_self] using cut_mul q'.law S S hs hs
    have hb := cut_ae q'.law T ht (cut q'.law S hs v)
    rw [hi (cut q'.law S hs v) (DFunLike.congr_fun he v)] at hb
    filter_upwards [hb, cut_ae q'.law S hs v, hv] with z hz hs' hv' hm
    by_contra hn
    rw [Set.indicator_of_notMem hn _, hs', Set.indicator_of_mem hm _, hv'] at hz
    exact one_ne_zero hz
  filter_upwards [hcut A q'.event ha q'.measurable (fun w => (hf w).mp),
    hcut q'.event A q'.measurable ha (fun w => (hf w).mpr)] with z hl hr
  exact ⟨hr, hl⟩

def refined (h : r.Cuts e e') (ho : r.Outer) : Refinement q q' J where
  toRecords := r
  ac := r.ac_of_cuts e e' h
  event := r.event_of_cuts e e' h
  outer := ho

end Records

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
