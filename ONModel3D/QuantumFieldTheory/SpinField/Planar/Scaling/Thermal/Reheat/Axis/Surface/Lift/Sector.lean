module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Present
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex

/-! Positive-time words generate a closed space invariant under the full
physical clock and the unshifted bounded readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical MeasureTheory
open Equator.Rigid.Special.Axis
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero moveEquiv)
open scoped InnerProductSpace ComplexConjugate

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Probe.Traces hm} {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}

open Filter Set Complex
open scoped Topology

private theorem orbit_mem (h : Probe.Clock C Ω) (K : Submodule ℂ H)
    (hK : IsClosed (K : Set H)) (x : H)
    (hheat : ∀ t : ℝ, 0 < t → C ((t:ℂ)*I) x ∈ K)
    {z : ℂ} (hz : 0 ≤ z.im) : C z x ∈ K := by
  have hKK : Kᗮᗮ = K :=
    K.orthogonal_orthogonal_eq_closure.trans hK.submodule_topologicalClosure_eq
  rw [← hKK, Submodule.mem_orthogonal]
  intro y hy
  let f (w : ℂ) := ⟪y, C w x⟫_ℂ
  let P : Set ℂ := {w : ℂ | 0 < w.im}
  have ho : IsOpen P := isOpen_lt continuous_const continuous_im
  have ha : AnalyticOnNhd ℂ f P := ((innerSL ℂ y).differentiable.comp_differentiableOn (h.orbit x)).analyticOnNhd ho
  have hheat_zero (t : ℝ) (ht : 0 < t) : f ((t : ℂ) * I) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (hheat t ht) hy
  have hline : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[>] (1 : ℝ)) (𝓝[≠] I) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun t : ℝ => (t : ℂ) * I) 1 := by fun_prop
      simpa only [ofReal_one, one_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (1 : ℝ) < t := ht
      change (t : ℂ) * I ≠ I
      intro he
      have he' : t = 1 := by simpa using congrArg Complex.im he
      exact ht'.ne he'.symm
  have hf : ∃ᶠ w in 𝓝[≠] I, f w = 0 := by
    refine hline.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hheat_zero t (zero_lt_one.trans (show (1 : ℝ) < t from ht))
  have hzero : EqOn f 0 P :=
    ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected (by simp [P]) hf
  have hc : ContinuousOn f (closure P) := by
    rw [show closure P = {w : ℂ | 0 ≤ w.im} from closure_setOfPred_lt_im 0]
    exact (innerSL ℂ y).continuous.comp_continuousOn (h.strong x)
  have hz' : z ∈ closure P := by
    rw [show closure P = {w : ℂ | 0 ≤ w.im} from closure_setOfPred_lt_im 0]
    exact hz
  exact hzero.of_subset_closure hc continuousOn_const subset_closure Subset.rfl hz'

def seeds (C : ℂ → H →L[ℂ] H) (Ω : H) (B : Cut → H →L[ℂ] H) : Set H :=
  {x | ∃ l : Steps, Positive l ∧ x = act C B l Ω}

def cyclic (C : ℂ → H →L[ℂ] H) (Ω : H) (B : Cut → H →L[ℂ] H) : Submodule ℂ H :=
  (Submodule.span ℂ (seeds C Ω B)).topologicalClosure

instance : CompleteSpace (cyclic C Ω B) :=
  (Submodule.span ℂ (seeds C Ω B)).isClosed_topologicalClosure.completeSpace_coe

omit [CompleteSpace H] in
theorem mem_cyclic {l : Steps} (hl : Positive l) : act C B l Ω ∈ cyclic C Ω B :=
  (Submodule.span ℂ (seeds C Ω B)).le_topologicalClosure
    (Submodule.subset_span ⟨l,hl,rfl⟩)

def origin (C : ℂ → H →L[ℂ] H) (Ω : H) (B : Cut → H →L[ℂ] H) : cyclic C Ω B :=
  ⟨Ω,mem_cyclic (l := []) (by simp [Positive])⟩

omit [CompleteSpace H] in
private theorem preserve (F : H →L[ℂ] H)
    (hf : ∀ l, Positive l → F (act C B l Ω) ∈ cyclic C Ω B) {x : H}
    (hx : x ∈ cyclic C Ω B) : F x ∈ cyclic C Ω B := by
  have hspan : Submodule.span ℂ (seeds C Ω B) ≤ (cyclic C Ω B).comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    exact hf l hl
  exact Submodule.topologicalClosure_minimal _ hspan
    ((Submodule.span ℂ (seeds C Ω B)).isClosed_topologicalClosure.preimage F.continuous) hx

variable (h : Wick T C Ω B)

include h

theorem Wick.time_mem {w : ℂ} (hw : 0 ≤ w.im) {x : H}
    (hx : x ∈ cyclic C Ω B) : C w x ∈ cyclic C Ω B := by
  refine preserve (C w) (fun l hl => ?_) hx
  refine orbit_mem h.clock _ (Submodule.isClosed_topologicalClosure _) _ ?_ hw
  intro t ht
  obtain ⟨r,hr,ha,_⟩ := present h.clock T B hl t ht
  rw [← ha]
  exact mem_cyclic hr

theorem Wick.cut_mem (b : Cut) {x : H} (hx : x ∈ cyclic C Ω B) : B b x ∈ cyclic C Ω B := by
  refine preserve (B b) (fun l hl => ?_) hx
  have ha (t : ℝ) (ht : 0 < t) :
      C ((t:ℂ)*I) (B b (act C B l Ω)) ∈ cyclic C Ω B :=
    mem_cyclic (l := (t,b)::l) (positive_cons.mpr ⟨ht,hl⟩)
  have hb := orbit_mem h.clock _ (Submodule.isClosed_topologicalClosure _) _ ha
    (show 0 ≤ (0 : ℂ).im by simp)
  simpa only [h.clock.zero,one_apply_eq_self,cyclic] using hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
