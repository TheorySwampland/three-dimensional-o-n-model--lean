module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Member
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Plane
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Average.Vacuum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The phase of the field on a compact test lies in the closed hull of the
Euclidean products of local contractions, together with its reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Critical.Rotation (Plane)
open Recovery.Plane (Realization space project vacuum)
open Recovery.Plane.Embedding (j)
open Margin.Sequence (Reading timePull timePull_apply)
open Probe (Traces trim)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Selection.Letter.Packet.Field.Annulus (move)
open Equator.Loop.Time
open Light.Plane (rectangle localNet)
open Local (products)
open scoped Topology ComplexConjugate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "E" => Light.Plane.Hilbert hν hv (ht.mono_left hu)
local notation "J" => j r hν hS ha hl hn hu hv ht he
local notation "T" => Light.Plane.time hν hv (ht.mono_left hu)
local notation "Ω" => Light.Plane.origin hν hv (ht.mono_left hu)

/-- The vector and its reflection, as one continuous real map. -/
def pairMap (b : ℝ) : Lp ℂ 2 Q.toMeasure →L[ℝ] E × E :=
  let A : Lp ℂ 2 Q.toMeasure →L[ℝ] E :=
    ((J).toContinuousLinearMap.comp (project Q)).restrictScalars ℝ
  A.prod (A.comp (((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 Q.toMeasure).comp
    ((Lp.compMeasurePreservingₗᵢ ℂ (turn b) (turn_preserving hν hS ha hl b)).toContinuousLinearMap.restrictScalars ℝ)))

theorem pairMap_apply (b : ℝ) (X : Lp ℂ 2 Q.toMeasure) :
    pairMap r hν hS ha hl hn hu hv ht he b X = pair r hν hS ha hl hn hu hv ht he b X := rfl

/-- The pair of X lies in the closed convex hull of the products. -/
def Inside (N : Set (E →L[ℂ] E)) (b : ℝ) (X : Lp ℂ 2 Q.toMeasure) : Prop :=
  ∀ (l : E × E →L[ℝ] ℝ) (m : ℝ), (∀ v ∈ products T Ω N b, |l v| ≤ m) →
    |l (pair r hν hS ha hl hn hu hv ht he b X)| ≤ m

theorem inside_closed {N : Set (E →L[ℂ] E)} {b : ℝ} {X : Lp ℂ 2 Q.toMeasure}
    (h : ∀ ε > (0:ℝ), ∃ Y : Lp ℂ 2 Q.toMeasure, Inside r hν hS ha hl hn hu hv ht he N b Y ∧ ‖X-Y‖ < ε) :
    Inside r hν hS ha hl hn hu hv ht he N b X := by
  intro l m hm
  let R := l.comp (pairMap r hν hS ha hl hn hu hv ht he b)
  have hc : IsClosed {Y | |R Y| ≤ m} := isClosed_le R.continuous.abs continuous_const
  refine hc.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  obtain ⟨Y,hY,hd⟩ := h ε hε
  exact ⟨Y,hY l m hm,by rwa [dist_eq_norm]⟩

private theorem phase_difference (x y : ℝ) :
    ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)‖ ≤ |x - y| := by
  have h : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      Complex.exp (Complex.I * y) * (Complex.exp (Complex.I * (x-y:ℝ)) - 1) := by
    rw [mul_sub,← Complex.exp_add,mul_one]
    congr 2
    push_cast
    ring
  rw [h,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The chart position of the spatial part of a point. -/
def chart (y : Plane) : ℂ := ⟨y 1,y 0⟩

theorem exponent (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) {M : MomentFamily 2}
    {hm : RepresentsMoments Q M} (T₀ : Traces hm) {F : SpinTest 2} (hF : HasCompactSupport ⇑F)
    {b η : ℝ} (hb : 0 < b) (hη : 0 < η) {d e : ℂ}
    (hin : ∀ x ∈ tsupport ⇑F, (0 < x 0 ∧ x 0 < 2*b) ∧
      ∀ y : Plane, ‖y - spot x‖ < η → chart y ∈ rectangle d e)
    (α : ℝ) {X : Lp ℂ 2 Q.toMeasure}
    (hX : ⇑X =ᵐ[Q.toMeasure] fun w => Complex.exp (Complex.I * (α + w F : ℝ))) :
    Inside r hν hS ha hl hn hu hv ht he
      {A | A ∈ localNet hν hv (ht.mono_left hu) (rectangle d e)} b X := by
  refine inside_closed r hν hS ha hl hn hu hv ht he fun ε hε => ?_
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
  obtain ⟨m,i,k,x,c,hx,hmono,hd⟩ := ordered r hν hS ha hl hn hu hv ht he hp hQ T₀ k₀ hF hO hFO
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
  let R (l : Fin m) := T₀.measurable (i l) (k l) (spot (x l))
  have hcut (l : Fin m) : ∃ (L : ℝ) (hL : 0 < L),
      ‖(trim Q (R l) hL).multiplier (vacuum Q) - T₀.vector (i l) (k l) (spot (x l))‖ < ε/(2*(K+1)) := by
    have hc := Probe.trim_vacuum_tendsto (R l) (T₀.real (i l) (k l) (spot (x l)))
      (fun n : ℕ => (n:ℝ)+1) (fun n => by positivity) (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    obtain ⟨n,hn'⟩ := (Metric.tendsto_nhds.mp hc (ε/(2*(K+1))) (by positivity)).exists
    exact ⟨(n:ℝ)+1,by positivity,by rwa [dist_eq_norm] at hn'⟩
  choose L hL hLd using hcut
  let B (l : Fin m) : Reading Q zeroRecord := trim Q (R l) (hL l)
  have hop (l : Fin m) : ∃ A ∈ localNet hν hv (ht.mono_left hu) (rectangle d e), IsSelfAdjoint A ∧
      ∀ x, A (J x) = J ((B l).multiplier x) :=
    colored r hν hS ha hl hn hu hv ht he hp hQ hm (i l) (Transfer.chartSmooth _ _) (Transfer.chartCompact _ _)
      (T₀.limit _ _ _) (R l) (T₀.real _ _ _) (hL l) (hplace l)
  choose A hAN hAs hAJ using hop
  -- one extra slice carries the constant phase
  have hs₀ : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < 2*b ∧ ∀ l, s₀ < x l 0 := by
    have h₁ : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Set.Ioo 0 (2*b) := Ioo_mem_nhdsGT (by positivity)
    have h₂ : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ l, u ∈ Set.Ioo 0 (x l 0) :=
      eventually_all.mpr fun l => Ioo_mem_nhdsGT (hx l).2.1.1
    obtain ⟨u,h₁,h₂⟩ := (h₁.and h₂).exists
    exact ⟨u,h₁.1,h₁.2,fun l => (h₂ l).2⟩
  obtain ⟨s₀,hs₀,hs₁,hs₂⟩ := hs₀
  let N : Set (E →L[ℂ] E) := {A | A ∈ localNet hν hv (ht.mono_left hu) (rectangle d e)}
  obtain ⟨Y,hY,hYp⟩ := member r hν hS ha hl hn hu hv ht he (s := (Fin.cons s₀ fun l => x l 0 : Fin (m+1) → ℝ))
    (Fin.cases hs₀ fun l => (hx l).2.1.1)
    (Fin.strictMono_cons.mpr ⟨fun l => hs₂ l,hmono⟩) (b := b) (Fin.cases hs₁ fun l => (hx l).2.1.2)
    (Fin.cons (Reading.one Q zeroRecord) B) (Fin.cons α c) (A := Fin.cons 1 A)
    (Fin.cases (IsSelfAdjoint.one _) hAs)
    (Fin.cases (fun x => by
      change J x = J ((Reading.one Q zeroRecord).multiplier x)
      rw [Reading.one_multiplier]) hAJ)
    (N := N) (Fin.cases (fun q => phase_mem (one_mem _) q) fun l q => phase_mem (hAN l) q)
  refine ⟨Y,fun l' m' hm' => hm' _ hYp,?_⟩
  let W := ∑ l, c l • timePull hν hS ha hl (x l 0) ((B l).multiplier (vacuum Q)).val
  have hW : ⇑W =ᵐ[Q.toMeasure] fun w =>
      ((∑ l, c l * (B l).value (move (Pi.single 0 (x l 0)) w) : ℝ) : ℂ) := by
    have h₁ (l : Fin m) : ⇑(c l • timePull hν hS ha hl (x l 0) ((B l).multiplier (vacuum Q)).val)
        =ᵐ[Q.toMeasure] fun w => ((c l * (B l).value (move (Pi.single 0 (x l 0)) w) : ℝ) : ℂ) := by
      have hB : ⇑((B l).multiplier (vacuum Q)).val =ᵐ[Q.toMeasure] fun w => ((B l).value w : ℂ) := by
        filter_upwards [(B l).multiplier_apply (vacuum Q),Recovery.Plane.vacuum_ae Q] with w h₁ h₂
        rw [h₁,h₂,mul_one]
      filter_upwards [Lp.coeFn_smul (c l) (timePull hν hS ha hl (x l 0) ((B l).multiplier (vacuum Q)).val),
        timePull_apply hν hS ha hl (x l 0) ((B l).multiplier (vacuum Q)).val,
        (Recovery.Plane.stationary hν hS ha hl (Pi.single 0 (x l 0))).quasiMeasurePreserving.ae_eq_comp hB]
        with w h₁ h₂ h₃
      rw [h₁,Pi.smul_apply,h₂]
      refine (congrArg (c l • ·) h₃).trans ?_
      change c l • (((B l).value (move (Pi.single 0 (x l 0)) w) : ℝ) : ℂ) = _
      rw [Complex.real_smul,← Complex.ofReal_mul]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun l =>
        c l • timePull hν hS ha hl (x l 0) ((B l).multiplier (vacuum Q)).val,ae_all_iff.mpr h₁] with w hw hw'
    change W w = _ at hw
    rw [hw,Finset.sum_apply,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun l _ => hw' l
  have hdiff : ‖X - Y‖ ≤ ‖reading hm F - W‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub X Y,Lp.coeFn_sub (reading hm F) W,hX,hY,reading_ae hm F,hW]
      with w h₁ h₂ h₃ h₄ h₅ h₆
    have hprod : (∏ l : Fin (m+1), Complex.exp (Complex.I * (Fin.cons α c : Fin (m+1) → ℝ) l *
        ((Fin.cons (Reading.one Q zeroRecord) B : Fin (m+1) → Reading Q zeroRecord) l).value
          (move (Pi.single 0 ((Fin.cons s₀ fun l => x l 0 : Fin (m+1) → ℝ) l)) w))) =
        Complex.exp (Complex.I * (α + ∑ l, c l * (B l).value (move (Pi.single 0 (x l 0)) w) : ℝ)) := by
      rw [Fin.prod_univ_succ,← Complex.exp_sum,← Complex.exp_add]
      congr 1
      simp only [Fin.cons_zero,Fin.cons_succ]
      change Complex.I * α * ((1:ℝ):ℂ) + _ = _
      push_cast
      rw [mul_one,mul_add,Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun l _ => mul_assoc _ _ _)
    rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄,h₅,h₆,hprod]
    refine (phase_difference _ _).trans_eq ?_
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,add_sub_add_left_eq_sub]
  have hrest : ‖(∑ l, c l • placed hν hS ha hl T₀ (i l) (k l) (x l)) - W‖ ≤ K * (ε/(2*(K+1))) := by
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
    (∑ l, c l • placed hν hS ha hl T₀ (i l) (k l) (x l)) W
  linarith only [hdiff,hrest,hfin,htri,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice
end
