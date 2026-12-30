module

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Average.Vacuum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Phase.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Phase.Member
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Exponent
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Exponent

/-! Keep a magnetic Weyl reading and its time reflection in the same physical product hull. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Phase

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

open Equator.Rigid.Special.Axis.Probe (chain increments)
open Equator.Rigid.Special.Axis.Divergence.Slice (phase phase_ae phase_intertwine)
open Equator.Rigid.Special.Axis.Margin.Sequence (Reading)
open Selection.Letter.Packet.Field.Plane (zeroRecord)

variable (r : Represents hS hQ T C Ω B J)

open Equator.Rigid.Special.Axis.Divergence.Slice
  (turn move_mirror increments_pos phase_norm phase_star)
open Equator.Rigid.Special.Axis.Divergence.Local (products ray)
open scoped ComplexConjugate

open Critical.Rotation (Plane)
open Equator.Rigid.Special.Axis.Divergence.Slice (reading reading_ae phase_mem spot chart phase_difference)
open Equator.Rigid.Special.Axis.Probe (trim)
open Equator.Loop.Time.Light.Plane (rectangle)

/-- The pair of X lies in the closed convex hull of the products. -/
def Inside (hS : IsRawField S) (hQ : Q ∈ family S) (J : Lp ℂ 2 Q.toMeasure →L[ℂ] H)
    (C : ℂ → H →L[ℂ] H) (Ω : H) (N : Set (H →L[ℂ] H)) (b : ℝ) (X : Lp ℂ 2 Q.toMeasure) : Prop :=
  ∀ (l : H × H →L[ℝ] ℝ) (m : ℝ), (∀ v ∈ products C Ω N b, |l v| ≤ m) →
    |l (pair hS hQ J b X)| ≤ m

theorem inside_closed {N : Set (H →L[ℂ] H)} {b : ℝ} {X : Lp ℂ 2 Q.toMeasure}
    (h : ∀ ε > (0:ℝ), ∃ Y : Lp ℂ 2 Q.toMeasure, Inside hS hQ J C Ω N b Y ∧ ‖X-Y‖ < ε) :
    Inside hS hQ J C Ω N b X := by
  intro l m hm
  let R := l.comp (pairMap hS hQ J b)
  have hc : IsClosed {Y | |R Y| ≤ m} := isClosed_le R.continuous.abs continuous_const
  refine hc.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  obtain ⟨Y,hY,hd⟩ := h ε hε
  exact ⟨Y,hY l m hm,by rwa [dist_eq_norm]⟩

variable {N : VonNeumannAlgebra H} {d e : ℂ}

include r in
theorem exponent (hN : ∀ k : Cut, k.d = d → k.e = e → B k ∈ N) {F : SpinTest 2} (hF : HasCompactSupport ⇑F)
    {b η : ℝ} (hb : 0 < b) (hη : 0 < η)
    (hin : ∀ x ∈ tsupport ⇑F, (0 < x 0 ∧ x 0 < 2*b) ∧
      ∀ y : Plane, ‖y - spot x‖ < η → Equator.Rigid.Special.Axis.Divergence.Slice.chart y ∈ rectangle d e)
    (α : ℝ) {X : Lp ℂ 2 Q.toMeasure}
    (hX : ⇑X =ᵐ[Q.toMeasure] fun w => Complex.exp (Complex.I * (α + w F : ℝ))) :
    Inside hS hQ J C Ω N b X := by
  refine inside_closed fun ε hε => ?_
  have hη' := half_pos hη
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp (Margin.spatialWindow_shrinks (η/2) hη')
  have hspot : Continuous spot := by
    unfold spot
    exact Transfer.swap.continuous.comp (continuous_snd.comp Reading.event.continuous)
  let O : Set (Point 2) := {x | 0 < x 0 ∧ x 0 < 2*b} ∩
    ⋃ x' ∈ tsupport ⇑F, {x | ‖spot x - spot x'‖ < η/2}
  have hO : IsOpen O := by
    refine IsOpen.inter ?_ (isOpen_biUnion fun x' _ => ?_)
    · exact (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 0) continuous_const)
    · exact isOpen_lt (hspot.sub continuous_const).norm continuous_const
  have hFO : tsupport ⇑F ⊆ O := fun x hx =>
    ⟨(hin x hx).1,Set.mem_biUnion hx (by change ‖spot x - spot x‖ < η/2; rwa [sub_self,norm_zero])⟩
  obtain ⟨m,i,k,x,c,hx,hmono,hd⟩ := ordered hS hQ T k₀ hF hO hFO
    (half_pos hε)
  have hplace (l : Fin m) : Transfer.planeComplex '' tsupport (Transfer.chartBump (k l) (spot (x l))) ⊆
      rectangle d e := by
    refine Transfer.chartInside _ _ _ _ fun y hy => ?_
    obtain ⟨x',hx',hxx⟩ := Set.mem_iUnion₂.mp (hx l).2.2
    refine (hin x' hx').2 y ?_
    have hy' : y - spot (x l) ∈ tsupport (Margin.spatialWindow (k l)) := by
      have he' : tsupport (Trace.bump (k l) (spot (x l))) =
          (Homeomorph.subRight (spot (x l))) ⁻¹' tsupport (Margin.spatialWindow (k l)) :=
        tsupport_comp_eq_preimage (Margin.spatialWindow (k l)) (Homeomorph.subRight (spot (x l)))
      rw [he'] at hy
      exact hy
    have h₁ := mem_ball_zero_iff.mp (hk₀ (k l) (hx l).1 hy')
    have h₂ := norm_sub_le_norm_sub_add_norm_sub y (spot (x l)) (spot x')
    have h₃ : ‖spot (x l) - spot x'‖ < η/2 := hxx
    linarith only [h₁,h₂,h₃]
  -- a cutoff for each trace, small in total
  let K := ∑ l, |c l|
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let R (l : Fin m) := T.measurable (i l) (k l) (spot (x l))
  have hcut (l : Fin m) : ∃ (L : ℝ) (hL : 0 < L),
      ‖(trim Q (R l) hL).multiplier (vacuum Q) - T.vector (i l) (k l) (spot (x l))‖ < ε/(2*(K+1)) := by
    have hc := Probe.trim_vacuum_tendsto (R l) (T.real (i l) (k l) (spot (x l)))
      (fun n : ℕ => (n:ℝ)+1) (fun n => by positivity) (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    obtain ⟨n,hn'⟩ := (Metric.tendsto_nhds.mp hc (ε/(2*(K+1))) (by positivity)).exists
    exact ⟨(n:ℝ)+1,by positivity,by rwa [dist_eq_norm] at hn'⟩
  choose L hL hLd using hcut
  let Z (l : Fin m) : Reading Q zeroRecord := trim Q (R l) (hL l)
  let U (l : Fin m) : Cut := ⟨⟨i l,k l,(0,spot (x l))⟩,L l,hL l,d,e,hplace l⟩
  -- one extra slice carries the constant phase
  have hs₀ : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < 2*b ∧ ∀ l, s₀ < x l 0 := by
    have h₁ : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Set.Ioo 0 (2*b) := Ioo_mem_nhdsGT (by positivity)
    have h₂ : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ l, u ∈ Set.Ioo 0 (x l 0) :=
      eventually_all.mpr fun l => Ioo_mem_nhdsGT (hx l).2.1.1
    obtain ⟨u,h₁,h₂⟩ := (h₁.and h₂).exists
    exact ⟨u,h₁.1,h₁.2,fun l => (h₂ l).2⟩
  obtain ⟨s₀,hs₀,hs₁,hs₂⟩ := hs₀
  let K' := (Fin.cons none fun l => some (U l) : Fin (m+1) → Option Cut)
  obtain ⟨Y,hY,hYp⟩ := member r (s := (Fin.cons s₀ fun l => x l 0 : Fin (m+1) → ℝ))
    (Fin.cases hs₀ fun l => (hx l).2.1.1)
    (Fin.strictMono_cons.mpr ⟨fun l => hs₂ l,hmono⟩) (b := b) (Fin.cases hs₁ fun l => (hx l).2.1.2)
    K' (Fin.cons α c) (N := N)
    (Fin.cases (fun q => phase_mem (one_mem N) q) fun l q => phase_mem (hN (U l) rfl rfl) q)
  refine ⟨Y,fun l' m' hm' => hm' _ hYp,?_⟩
  let W := ∑ l, c l • forward hS hQ (x l 0) ((Z l).multiplier (vacuum Q)).val
  have hW : ⇑W =ᵐ[Q.toMeasure] fun w =>
      ((∑ l, c l * (Z l).value (move (Pi.single 0 (x l 0)) w) : ℝ) : ℂ) := by
    have h₁ (l : Fin m) : ⇑(c l • forward hS hQ (x l 0) ((Z l).multiplier (vacuum Q)).val)
        =ᵐ[Q.toMeasure] fun w => ((c l * (Z l).value (move (Pi.single 0 (x l 0)) w) : ℝ) : ℂ) := by
      have hB : ⇑((Z l).multiplier (vacuum Q)).val =ᵐ[Q.toMeasure] fun w => ((Z l).value w : ℂ) := by
        filter_upwards [(Z l).multiplier_apply (vacuum Q),Recovery.Plane.vacuum_ae Q] with w h₁ h₂
        rw [h₁,h₂,mul_one]
      filter_upwards [Lp.coeFn_smul (c l) (forward hS hQ (x l 0) ((Z l).multiplier (vacuum Q)).val),
        forward_ae hS hQ (x l 0) ((Z l).multiplier (vacuum Q)).val,
        (Surface.stationary hS hQ (Pi.single 0 (x l 0))).quasiMeasurePreserving.ae_eq_comp hB]
        with w h₁ h₂ h₃
      rw [h₁,Pi.smul_apply,h₂]
      refine (congrArg (c l • ·) h₃).trans ?_
      change c l • (((Z l).value (move (Pi.single 0 (x l 0)) w) : ℝ) : ℂ) = _
      rw [Complex.real_smul,← Complex.ofReal_mul]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun l =>
        c l • forward hS hQ (x l 0) ((Z l).multiplier (vacuum Q)).val,ae_all_iff.mpr h₁] with w hw hw'
    change W w = _ at hw
    rw [hw,Finset.sum_apply,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun l _ => hw' l
  have hdiff : ‖X - Y‖ ≤ ‖reading hm F - W‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub X Y,Lp.coeFn_sub (reading hm F) W,hX,hY,reading_ae hm F,hW]
      with w h₁ h₂ h₃ h₄ h₅ h₆
    have hprod : (∏ l : Fin (m+1), Complex.exp (Complex.I * (Fin.cons α c : Fin (m+1) → ℝ) l *
        (observation T (K' l)).value
          (move (Pi.single 0 ((Fin.cons s₀ fun l => x l 0 : Fin (m+1) → ℝ) l)) w))) =
        Complex.exp (Complex.I * (α + ∑ l, c l * (Z l).value (move (Pi.single 0 (x l 0)) w) : ℝ)) := by
      rw [Fin.prod_univ_succ,← Complex.exp_sum,← Complex.exp_add]
      congr 1
      simp only [K',Fin.cons_zero,Fin.cons_succ]
      change Complex.I * α * ((1:ℝ):ℂ) + _ = _
      push_cast
      rw [mul_one,mul_add,Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun l _ => mul_assoc _ _ _)
    rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄,h₅,h₆,hprod]
    refine (phase_difference _ _).trans_eq ?_
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,add_sub_add_left_eq_sub]
  have hrest : ‖(∑ l, c l • placed hS hQ T (i l) (k l) (x l)) - W‖ ≤ K * (ε/(2*(K+1))) := by
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    refine norm_sum_le_of_le _ fun l _ => ?_
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [placed,← map_sub,LinearIsometry.norm_map,norm_sub_rev]
    exact (hLd l).le
  have hfin : K * (ε/(2*(K+1))) < ε/2 := by
    rw [mul_div_assoc',div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith only [hε,hK]
  have htri := norm_sub_le_norm_sub_add_norm_sub (reading hm F)
    (∑ l, c l • placed hS hQ T (i l) (k l) (x l)) W
  linarith only [hdiff,hrest,hfin,htri,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Phase
end
