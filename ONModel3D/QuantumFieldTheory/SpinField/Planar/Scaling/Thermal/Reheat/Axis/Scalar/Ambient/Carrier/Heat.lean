module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Relations

/-! Positive magnetic words map into the thermal space by a contraction intertwining the heat flow and bounded cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier

section

open Critical Filter MeasureTheory QFTInfra.Foundation
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component zeroRecord_le)
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero measurable_move)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin (slabTime slabTest)
open Reheat.Axis.Surface.Lift (Cut Steps Wick Positive act observe observeNeg)
open scoped Topology ContDiff InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}

open Equator.Rigid.Special.Axis.Probe (Traces Clock)
open Reheat.Axis.Surface.Lift (positive_cons heat_add observe_move)
open Recovery.Plane (vacuum vacuum_ae)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℂ → H →L[ℂ] H} {B : Cut → H →L[ℂ] H} {Ω : H}
    {hS : IsRawField S} {hQ : Q ∈ family S} {T : Traces hm}
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] H}

abbrev Index := {l : Steps // Surface.Lift.Positive l}

def basis (hS : IsRawField S) (hQ : Q ∈ family S) (T : Traces hm) (i : Index) :=
  word hS hQ T i.val

def future (hS : IsRawField S) (hQ : Q ∈ family S) (T : Traces hm) := sector (basis hS hQ T)

theorem word_mem (hS : IsRawField S) (hQ : Q ∈ family S) (T : Traces hm)
    {l : Steps} (hl : Surface.Lift.Positive l) : word hS hQ T l ∈ future hS hQ T :=
  base (basis hS hQ T) ⟨l,hl⟩

theorem vacuum_mem (hS : IsRawField S) (hQ : Q ∈ family S) (T : Traces hm) :
    (vacuum Q).val ∈ future hS hQ T :=
  word_mem hS hQ T (show Surface.Lift.Positive [] by simp [Surface.Lift.Positive])

theorem future_closed (hS : IsRawField S) (hQ : Q ∈ family S) (T : Traces hm) :
    IsClosed (future hS hQ T : Set (Lp ℂ 2 Q.toMeasure)) :=
  Submodule.isClosed_topologicalClosure _

theorem word_pair (hS : IsRawField S) (hQ : Q ∈ family S) (h : Wick T C Ω B)
    {l r : Steps} (hl : Surface.Lift.Positive l) (hr : Surface.Lift.Positive r) :
    ⟪act C B l Ω,act C B r Ω⟫_ℂ =
      ⟪reverse hS hQ (word hS hQ T l),word hS hQ T r⟫_ℂ := by
  have he := Surface.Lift.Wick.gram hS hQ h hl hr (le_refl (0 : ℝ))
  simp only [Complex.ofReal_zero,zero_mul,h.clock.zero,one_apply_eq_self] at he
  rw [he,L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  have hv := observe_turn hS hQ T l 0
  rw [neg_zero] at hv
  filter_upwards [reverse_ae hS hQ (word hS hQ T l),
    (mirror_preserving hS hQ).quasiMeasurePreserving.ae_eq_comp (word_ae hS hQ T l),
    word_ae hS hQ T r,hv] with w h₁ h₂ h₃ h₄
  dsimp only [Function.comp_apply] at h₁ h₂ h₄
  rw [h₁,h₂,h₃,h₄,RCLike.inner_apply]
  simp [mul_comm]

/-- The Hilbert space and clock are provided by the actual heated plane. -/
structure Represents (hS : IsRawField S) (hQ : Q ∈ family S) (T : Traces hm)
    (C : ℂ → H →L[ℂ] H) (Ω : H) (B : Cut → H →L[ℂ] H)
    (J : Lp ℂ 2 Q.toMeasure →L[ℂ] H) : Prop where
  wick : Wick T C Ω B
  norm : ‖J‖ ≤ 1
  exact_word : ∀ {l : Steps}, Surface.Lift.Positive l → J (word hS hQ T l) = act C B l Ω

theorem represents (hS : IsRawField S) (hQ : Q ∈ family S) (h : Wick T C Ω B) :
    ∃ J : Lp ℂ 2 Q.toMeasure →L[ℂ] H, Represents hS hQ T C Ω B J := by
  obtain ⟨J,hn,hJ⟩ := extend (X := basis hS hQ T) (Y := fun i => act C B i.val Ω)
    (U := reverse hS hQ) fun i j => word_pair hS hQ h i.property j.property
  exact ⟨J,h,hn,fun {l} hl => hJ ⟨l,hl⟩⟩

namespace Represents

variable (r : Represents hS hQ T C Ω B J)

include r

theorem unit : J (vacuum Q).val = Ω :=
  r.exact_word (show Surface.Lift.Positive [] by simp [Surface.Lift.Positive])

theorem gram {x y : Lp ℂ 2 Q.toMeasure} (hx : x ∈ future hS hQ T) (hy : y ∈ future hS hQ T) :
    ⟪J x,J y⟫_ℂ = ⟪reverse hS hQ x,y⟫_ℂ :=
  reflected (X := basis hS hQ T) (Y := fun i => act C B i.val Ω)
    (fun i j => word_pair hS hQ r.wick i.property j.property)
    (fun i => r.exact_word i.property) hx hy

end Represents

end

section

open Critical Filter MeasureTheory QFTInfra.Foundation
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component zeroRecord_le)
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero measurable_move)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin (slabTime slabTest)
open Reheat.Axis.Surface.Lift (Cut Steps Wick Positive act observe observeNeg)
open scoped Topology ContDiff InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}

open Equator.Rigid.Special.Axis.Probe (Traces Clock)
open Reheat.Axis.Surface.Lift (positive_cons heat_add observe_move)
open Recovery.Plane (vacuum vacuum_ae)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℂ → H →L[ℂ] H} {B : Cut → H →L[ℂ] H} {Ω : H}
    {hS : IsRawField S} {hQ : Q ∈ family S} {T : Traces hm}
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] H}

variable (r : Represents hS hQ T C Ω B J)
    {x : Lp ℂ 2 Q.toMeasure} {s : ℝ}

theorem forward_mem (hs : 0 ≤ s) (hx : x ∈ future hS hQ T) :
    forward hS hQ s x ∈ future hS hQ T := by
  refine takes (X := basis hS hQ T) (Z := basis hS hQ T)
    (J := (forward hS hQ s).toContinuousLinearMap) (fun i => ?_) hx
  obtain ⟨l,hl,he,_⟩ := shifted_word hS hQ T i.property hs
  exact he ▸ word_mem hS hQ T hl

theorem cut_mem (k : Cut) (hx : x ∈ future hS hQ T) :
    cut T k x ∈ future hS hQ T := by
  refine takes (X := basis hS hQ T) (Z := basis hS hQ T) (J := cut T k) (fun i => ?_) hx
  let v := cut T k (basis hS hQ T i)
  have ht := (continuous_forward hS hQ v).continuousWithinAt
    (s := Set.Ioi 0) (x := 0)
  rw [ContinuousWithinAt,forward_zero] at ht
  refine (future_closed hS hQ T).mem_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact word_mem hS hQ T (positive_cons.mpr ⟨ht,i.property⟩ : Surface.Lift.Positive ((t,k)::i.val))

theorem clock_limit (h : Clock C Ω) (z : H) :
    Tendsto (fun s : ℝ => C ((s:ℂ)*Complex.I) z) (𝓝[>] 0) (𝓝 z) := by
  have hline : Tendsto (fun s : ℝ => (s : ℂ) * Complex.I) (𝓝[>] (0 : ℝ))
      (𝓝[{z : ℂ | 0 ≤ z.im}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : ContinuousAt (fun s : ℝ => (s : ℂ) * Complex.I) 0 := by fun_prop
      simpa only [Complex.ofReal_zero,zero_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using (show (0 : ℝ) < t from ht).le
  have he := (h.strong z 0 (by simp)).tendsto.comp hline
  change Tendsto (fun s : ℝ => C ((s:ℂ)*Complex.I) z)
    (𝓝[>] 0) (𝓝 (C 0 z)) at he
  simpa only [h.zero,one_apply_eq_self] using he

namespace Represents

include r

theorem forward_map (hs : 0 ≤ s) (hx : x ∈ future hS hQ T) :
    J (forward hS hQ s x) = C ((s:ℂ)*Complex.I) (J x) := by
  refine on_sector (X := basis hS hQ T)
    (A := J.comp (forward hS hQ s).toContinuousLinearMap)
    (B := (C ((s:ℂ)*Complex.I)).comp J) (fun i => ?_) hx
  obtain ⟨l,hl⟩ := i
  change J (forward hS hQ s (word hS hQ T l)) = C _ (J (word hS hQ T l))
  rw [r.exact_word hl]
  cases l with
  | nil =>
    rw [word,shifted_vacuum,r.unit,act,one_apply_eq_self]
    exact (r.wick.clock.fixed (by simpa using hs)).symm
  | cons z l =>
    obtain ⟨t,k⟩ := z
    obtain ⟨ht,hl⟩ := positive_cons.mp hl
    have hst : Surface.Lift.Positive ((s+t,k)::l) :=
      positive_cons.mpr ⟨add_pos_of_nonneg_of_pos hs ht,hl⟩
    rw [word,forward_add,← word,r.exact_word hst,act,act,heat_add r.wick.clock hs ht.le]
    simp only [mul_apply_eq_comp]

theorem cut_map (k : Cut) (hx : x ∈ future hS hQ T) :
    J (cut T k x) = B k (J x) := by
  refine on_sector (X := basis hS hQ T) (A := J.comp (cut T k))
    (B := (B k).comp J) (fun i => ?_) hx
  let v := cut T k (basis hS hQ T i)
  have ht := (continuous_forward hS hQ v).continuousWithinAt
    (s := Set.Ioi 0) (x := 0)
  rw [ContinuousWithinAt,forward_zero] at ht
  refine tendsto_nhds_unique_of_eventuallyEq ((J.continuous.tendsto _).comp ht)
    (clock_limit r.wick.clock (B k (J (basis hS hQ T i)))) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : Surface.Lift.Positive ((t,k)::i.val) := positive_cons.mpr ⟨ht,i.property⟩
  change J (word hS hQ T ((t,k)::i.val)) = C _ (B k (J (word hS hQ T i.val)))
  rw [r.exact_word hp,r.exact_word i.property,act,mul_apply_eq_comp,mul_apply_eq_comp]

end Represents

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier
end
