module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Heat.Moment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Heat.Moment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Norm
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Estimate

/-! A moment bound for differences of clipped magnetic readings yields operator-norm convergence after heat damping. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Gap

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

open Equator.Rigid (line)
open Equator.Rigid.Special.Axis.Probe (Letter level_pos level_top)
open Equator.Rigid.Special.Axis.Transfer (clipDifference abs_clipDifference_le abs_clipDifference_le_sq
  continuous_clipDifference)
open Scalar.Ambient.Carrier (word word_mem word_ae cut_mem cut_ae forward forward_ae
  forward_mem reverse reverse_ae mirror_preserving observe_turn Represents)
open Surface.Lift (heat_self seeds)
open NonGaussian.Charge.Truncation (clip)

variable (hS hQ T) (b : Letter) {c d s : ℝ} (hc : 0 < c) (hd : 0 < d)

section

local notation "bulk" => Scalar.Ambient.Carrier.cut
local notation "domain" => Scalar.Ambient.Carrier.future

def op (hS : IsRawField S) (hQ : Q ∈ family S) (T : Traces hm) (b : Letter)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (s : ℝ) :=
  let F := (forward hS hQ s).toContinuousLinearMap
  F * (bulk T (cut b hc) - bulk T (cut b hd)) * F

variable {x : Lp ℂ 2 Q.toMeasure}

theorem op_ae (s : ℝ) (x : Lp ℂ 2 Q.toMeasure) :
    ⇑(op hS hQ T b hc hd s x) =ᵐ[Q.toMeasure] fun w =>
      (clipDifference c d (T.read b.color b.level b.point.2 (move (Pi.single 0 s) w)) : ℂ) *
        x (move (Pi.single 0 (s+s)) w) := by
  let Y := forward hS hQ s x
  let X := bulk T (cut b hc) Y - bulk T (cut b hd) Y
  have h := (Surface.stationary hS hQ (Pi.single 0 s)).quasiMeasurePreserving
  change ⇑(forward hS hQ s X) =ᵐ[Q.toMeasure] _
  filter_upwards [forward_ae hS hQ s X,h.ae_eq_comp (Lp.coeFn_sub (bulk T (cut b hc) Y)
      (bulk T (cut b hd) Y)),h.ae_eq_comp (cut_ae T (cut b hc) Y),
    h.ae_eq_comp (cut_ae T (cut b hd) Y),h.ae_eq_comp (forward_ae hS hQ s x)]
    with w h₁ h₂ h₃ h₄ h₅
  dsimp only [Function.comp_apply] at h₁ h₂ h₃ h₄ h₅
  rw [h₁,show X (move (Pi.single 0 s) w) = _ from h₂,Pi.sub_apply,h₃,h₄,
    show Y (move (Pi.single 0 s) w) = _ from h₅,move_add,← Pi.single_add,← sub_mul,
    ← Complex.ofReal_sub]
  rfl

def trace (T : Traces hm) (b : Letter) (c d s : ℝ) (n : ℕ) (w : Field 2) :=
  ∏ j ∈ Finset.range n, clipDifference c d
    (T.read b.color b.level b.point.2 (move (Pi.single 0 (s+2*s*(j:ℝ))) w))

private theorem trace_succ (c d s : ℝ) (n : ℕ) (w : Field 2) :
    trace T b c d s (n+1) w =
      clipDifference c d (T.read b.color b.level b.point.2 (move (Pi.single 0 s) w)) *
      trace T b c d s n (move (Pi.single 0 (s+s)) w) := by
  unfold trace
  rw [Finset.prod_range_succ',mul_comm]
  simp only [Nat.cast_zero,Nat.cast_succ,mul_zero,add_zero,move_add,← Pi.single_add]
  have he (j : ℕ) : s + 2*s*((j:ℝ)+1) = s + 2*s*(j:ℝ) + (s+s) := by ring
  simp only [he]

theorem power_ae (s : ℝ) (x : Lp ℂ 2 Q.toMeasure) (n : ℕ) :
    ⇑((op hS hQ T b hc hd s ^ n) x) =ᵐ[Q.toMeasure] fun w =>
      (trace T b c d s n w : ℂ) * x (move (Pi.single 0 (2*s*(n:ℝ))) w) := by
  induction n with
  | zero => exact .of_forall fun w => by simp [trace,move_zero]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    filter_upwards [op_ae hS hQ T b hc hd s ((op hS hQ T b hc hd s ^ n) x),
      (Surface.stationary hS hQ (Pi.single 0 (s+s))).quasiMeasurePreserving.ae_eq_comp ih]
      with w h₁ h₂
    dsimp only [Function.comp_apply] at h₂
    rw [h₁,h₂,move_add,← Pi.single_add,trace_succ,Complex.ofReal_mul,← mul_assoc (G := ℂ),
      show 2*s*(n:ℝ) + (s+s) = 2*s*((n+1:ℕ):ℝ) by push_cast; ring]

variable (R : Represents hS hQ T C Ω B J)
include R

theorem power (hs : 0 < s) (hx : x ∈ domain hS hQ T) (n : ℕ) :
    (op hS hQ T b hc hd s ^ n) x ∈ domain hS hQ T ∧
      J ((op hS hQ T b hc hd s ^ n) x) = (Probe.damp C s (B (cut b hc) - B (cut b hd)) ^ n) (J x) := by
  induction n with
  | zero => simpa only [pow_zero,one_apply_eq_self] using And.intro hx (rfl : J x = J x)
  | succ n ih =>
    obtain ⟨hm,he⟩ := ih
    have hf := forward_mem hs.le hm
    have hg := Submodule.sub_mem _ (cut_mem (cut b hc) hf) (cut_mem (cut b hd) hf)
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    refine ⟨forward_mem hs.le hg,?_⟩
    change J (forward hS hQ s (_ - _)) = _
    erw [R.forward_map hs.le hg,map_sub,R.cut_map _ hf,R.cut_map _ hf,
      R.forward_map hs.le hm,he,Probe.damp,mul_apply_eq_comp,mul_apply_eq_comp,_root_.sub_apply]

theorem power_pair (hs : 0 < s) (n : ℕ) {l : Steps} (hl : Surface.Lift.Positive l) :
    ⟪act C B l Ω,(Probe.damp C s (B (cut b hc) - B (cut b hd)) ^ n) (act C B l Ω)⟫_ℂ =
      ((∫ w, observeNeg T l 0 w * (trace T b c d s n w * observe T l (2*s*(n:ℝ)) w)
        ∂Q.toMeasure : ℝ) : ℂ) := by
  have hx := word_mem hS hQ T hl
  obtain ⟨hu,he⟩ := power hS hQ T b hc hd R hs hx n
  rw [← R.exact_word hl,← he,R.gram hx hu,L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  have hv := observe_turn hS hQ T l 0
  rw [neg_zero] at hv
  filter_upwards [reverse_ae hS hQ (word hS hQ T l),
    (mirror_preserving hS hQ).quasiMeasurePreserving.ae_eq_comp (word_ae hS hQ T l),
    power_ae hS hQ T b hc hd s (word hS hQ T l) n,
    (Surface.stationary hS hQ (Pi.single 0 (2*s*(n:ℝ)))).quasiMeasurePreserving.ae_eq_comp
      (word_ae hS hQ T l),hv] with w h₁ h₂ h₃ h₄ h₅
  dsimp only [Function.comp_apply] at h₁ h₂ h₄ h₅
  rw [h₁,h₂,h₃,h₄,h₅,observe_move,zero_add,RCLike.inner_apply]
  simp [mul_comm]

end

include hc hd in
private theorem trace_integrable (s : ℝ) (n : ℕ) :
    Integrable (fun w => |trace T b c d s n w|) Q.toMeasure := by
  have hm : Measurable (trace T b c d s n) := by
    unfold trace
    refine Finset.measurable_fun_prod _ fun i _ => ?_
    exact (continuous_clipDifference _ _).measurable.comp
      (((T.measurable _ _ _).mono zeroRecord_le le_rfl).comp (measurable_move _))
  refine (integrable_const ((c+d)^n)).mono' hm.abs.aestronglyMeasurable ?_
  refine .of_forall fun w => ?_
  rw [Real.norm_eq_abs,abs_abs,trace,Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun _ _ => abs_clipDifference_le hc.le hd.le _)).trans_eq ?_
  rw [Finset.prod_const,Finset.card_range]

variable {η a D : ℝ} (hg : Growth η a D) (hη : 0 < η) (ha : 0 < a) (hD : 0 < D)
    (hline : Strict (line Q) η)

include hS hQ hg hη ha hD hline

private theorem trace_bound (hs : 0 < s) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    (∫ w, |trace T b c d s n w| ∂Q.toMeasure) ≤ ((c⁻¹+d⁻¹) * Probe.rate Q b.plane s)^n := by
  simp only [trace,Finset.abs_prod]
  exact absolute_moments hS hg hη ha hD hQ hline b.plane_nonneg hs hm
    b.plane_smooth b.plane_compact (T.limit b.color b.level b.point.2)
    (T.real b.color b.level b.point.2) (continuous_clipDifference c d)
    (abs_clipDifference_le hc.le hd.le) (by positivity) (abs_clipDifference_le_sq hc hd) n

variable (h : Wick T C Ω B) (ht : cyclic C Ω B = ⊤)

include h ht

theorem norm (hs : 0 < s) (hc : 0 < c) (hd : 0 < d) :
    ‖Probe.damp C s (B (cut b hc)) - Probe.damp C s (B (cut b hd))‖ ≤
      (c⁻¹+d⁻¹) * Probe.rate Q b.plane s := by
  obtain ⟨J,R⟩ := Scalar.Ambient.Carrier.represents hS hQ h
  have hR := rate_nonneg hS hg hη ha hD hQ hline b.plane_nonneg hs
  have hsA := Transfer.sandwich_selfAdjoint (heat_self h.clock hs.le)
    ((h.self (cut b hc)).sub (h.self (cut b hd)))
  have HD : Dense (Submodule.span ℂ (seeds C Ω B) : Set H) := by
    intro x
    change x ∈ cyclic C Ω B
    rw [ht]
    exact Submodule.mem_top
  have heq : Probe.damp C s (B (cut b hc)) - Probe.damp C s (B (cut b hd)) =
      Probe.damp C s (B (cut b hc) - B (cut b hd)) := by
    simp only [Probe.damp,mul_sub,sub_mul]
  rw [heq]
  refine norm_bound hsA (mul_nonneg (by positivity) hR) HD ?_
  rintro _ ⟨l,hl,rfl⟩
  obtain ⟨K,hK,hp,hq⟩ := ends_bound T l
  refine ⟨K*K,mul_nonneg hK hK,fun n => ?_⟩
  rw [power_pair hS hQ T b hc hd R hs n hl,Complex.ofReal_re]
  have hb := trace_bound hS hQ T b hg hη ha hD hline hs hc hd n
  have hi := trace_integrable T b hc hd s n
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul (K*K)) ?_).trans ?_
  · refine .of_forall fun w => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_mul,mul_assoc K K]
    rw [show K * (K * |trace T b c d s n w|) = K * (|trace T b c d s n w| * K) by ring]
    exact mul_le_mul (hq _ _) (mul_le_mul_of_nonneg_left (hp _ _) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hK
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (mul_nonneg hK hK)

theorem limit (hs : 0 < s) :
    ∃ L, Tendsto (fun n => Probe.damp C s (B (cut b (level_pos n)))) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hl₀ : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹ * Probe.rate Q b.plane s) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using
      (tendsto_inv_atTop_zero.comp level_top).mul_const (Probe.rate Q b.plane s)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hl₀.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N,fun m hm' n hn' => ?_⟩
  rw [dist_eq_norm]
  refine (norm hS hQ T b hg hη ha hD hline h ht hs (level_pos m) (level_pos n)).trans_lt ?_
  rw [add_mul,← add_halves ε]
  exact add_lt_add (hN m hm') (hN n hn')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Gap
end
