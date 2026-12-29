module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Sharp.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp.Bound

/-! A bounded approximation of the moving inner predictor has the same
collar pairings as its smaller radial reader, up to the clipping error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Sharp

open Critical Critical.Interaction MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open Planar.Recovery
open Planar.Recovery.Strong.Magnetic (info)
open Thermal.Bond (Magnetic Observable probe width)
open Thermal.Bond.Single
open Thermal.Bond.Single.Barrier.Compact (Approximation Weak vector_smul vector_unit predicted_smul weak)
open Thermal.Bond.Single.Barrier.Compact.Variable (Active)
open Thermal.Bond.Single.History.Moment (DX)
open Read.Sharp (index half ringScale collar_le radius_le)
open scoped Topology InnerProductSpace BoundedContinuousFunction

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {X G : ℕ → Observable} {p : Ultrafilter ℕ}
    {Δ ρ K M c d : ℝ} {t : Spacing} {v w : Magnetic Q}

theorem collar_pair (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hw : Origin ν hS f h.pos p (half t) X w)
    (hv : Weak hS f h.pos p (fun i => vector ν (G i)) v)
    (hd : ∀ᶠ i in p, ‖vector ν (signal ν t (u i) (X i)) - c • vector ν (G i)‖ ≤ d)
    {z : Magnetic Q} (hz : Germ (ringScale t) z) :
    ⟪c • v-w,z⟫_ℝ ≤ d * ‖z‖ := by
  let E := {y : Magnetic Q | ⟪c • v-w,y⟫_ℝ ≤ d * ‖y‖}
  have he : IsClosed E := isClosed_le (continuous_const.inner continuous_id)
    (continuous_const.mul continuous_norm)
  suffices z ∈ closure E by rwa [he.closure_eq] at this
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hm : AEStronglyMeasurable[info (shell (ringScale t))] z Q.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mp (Collar.mem.mpr hz)
  obtain ⟨F,hF,hF'⟩ := Wall.approximate hm hε
  refine ⟨probe Q F,?_,hF'⟩
  have ht := ((hv F).const_mul c).sub (hw.pair hν (Read.Sharp.outside hF))
  have hl := (((Thermal.Bond.tendsto_read_sq ν hS f h.limit.1 F).sqrt).mono_left hk).const_mul d
  simp only [Real.sqrt_sq (norm_nonneg _)] at hl
  change ⟪c • v-w,probe Q F⟫_ℝ ≤ d * ‖probe Q F‖
  rw [inner_sub_left,real_inner_smul_left]
  refine le_of_tendsto_of_tendsto ht hl ?_
  filter_upwards [hd] with i hi
  rw [norm_sub_rev] at hi
  have ht' := (real_inner_le_norm (c • vector ν (G i) - vector ν (signal ν t (u i) (X i)))
    (Thermal.Bond.read ν hS f (reciprocal (u i) (h.pos i)) F)).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  rw [inner_sub_left,real_inner_smul_left,sample_pair hν hS f (h.pos i) (Read.Sharp.outside hF)] at ht'
  exact ht'

theorem collar_norm (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (sc : Scales Q Δ) (hw : Origin ν hS f h.pos p (half t) X w)
    (hv : Weak hS f h.pos p (fun i => vector ν (G i)) v)
    (hd : ∀ᶠ i in p, ‖vector ν (signal ν t (u i) (X i)) - c • vector ν (G i)‖ ≤ d)
    (hc : 0 < c) (he : 0 ≤ d) :
    ‖Collar.project (ringScale t) v‖ ≤ (‖back sc (half t) w‖+d)/c := by
  let z := Collar.project (ringScale t) v
  have hz : Germ (ringScale t) z := Collar.germ _ _
  rcases (norm_nonneg z).eq_or_lt with hn|hn
  · exact hn.ge.trans (by positivity)
  rw [le_div_iff₀ hc]
  apply le_of_mul_le_mul_right _ hn
  have hb := collar_pair hν hS h hk hw hv hd hz
  rw [inner_sub_left,real_inner_smul_left,← Collar.inner hz,
    real_inner_self_eq_norm_sq] at hb
  change c * ‖z‖^2 - ⟪w,z⟫_ℝ ≤ _ at hb
  change ‖z‖ * c * ‖z‖ ≤ _
  linarith only [hb,collar_le sc w hz]

theorem upper (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (sc : Scales Q Δ) (hw : Origin ν hS f h.pos p (half t) X w)
    (hX : Approximation ν (fun i => index t (u i)) p (fun i => signal ν t (u i) (X i)))
    (hd : 0 < d) :
    ∀ᶠ i in p, ratio ν t (u i) (X i) ≤ ‖back sc (half t) w‖ + d := by
  let e := d/3
  let B := ‖back sc (half t) w‖
  have he : 0 < e := by unfold e; positivity
  obtain ⟨c,hc,G,hg⟩ := hX e he
  obtain ⟨v,_,hv⟩ := weak (x := fun i => vector ν (G i)) hS h.limit.1 hk zero_le_one
    (hg.mono fun _ hi => vector_unit hi.1)
  have hs := collar_norm hν hS h hk sc hw hv (hg.mono fun _ hi => hi.2.2) hc he.le
  have ht := Barrier.Compact.Scaled.bound hν hS hf h.strict.tendsto_atTop h.limit.1 hk t
    (hg.mono fun _ hi => hi.1) hv (hg.mono fun _ hi => hi.2.1) (sq_pos_of_pos (div_pos he hc))
  filter_upwards [hg,ht] with i hi hj
  let R := width 1 (index t (u i))
  have h₁ : ‖predicted ν R (signal ν t (u i) (X i)) - predicted ν R (c • G i)‖ ≤ e := by
    refine (predict_contraction hν R _ _).trans ?_
    rw [vector_smul]
    exact hi.2.2
  have h₂ : ‖predicted ν R (G i)‖ ≤ (B+e)/c + e/c := by
    apply le_of_sq_le_sq _ (by unfold B; positivity)
    rw [← real_inner_self_eq_norm_sq,inner_predicted hν]
    have hh : 0 ≤ (B+e)/c * (e/c) := by unfold B; positivity
    have hsq : ‖Collar.project (ringScale t) v‖^2 ≤ ((B+e)/c)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hs _
    unfold ringScale at hsq
    exact hj.trans (by linarith only [hh,hsq])
  rw [← prediction ν t (u i) (X i)]
  refine (norm_le_norm_sub_add _ (predicted ν R (c • G i))).trans ?_
  refine (add_le_add h₁ (show ‖predicted ν R (c • G i)‖ ≤ B+e+e from ?_)).trans_eq ?_
  · rw [predicted_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left h₂ hc.le).trans_eq
      (by rw [mul_add,mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne'])
  unfold B e
  ring

theorem bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hρ : 0 < ρ) (hr : ρ < 3) (hK : 0 < K) (hM : 0 < M)
    (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i)) (hs : t.val ≤ 1)
    {sc : Scales Q Δ} {x : space Q Δ} (hx : Reader ν hS f h.pos p sc (half t) X x)
    (hd : 0 < d) :
    ∀ᶠ i in p, DX ν (X i) (width t.val (u i)) / DX ν (X i) (width 1 (u i)) ≤ ‖x‖ + d := by
  obtain ⟨w,hw,_,hx'⟩ := hx
  rw [hx']
  have ha' := approximate hν hρ hr hK hM hs (h.strict.tendsto_atTop.mono_left hk) ht hm ha
  filter_upwards [upper hν hS hf h hk sc hw ha' hd] with i hi
  exact (div_le_div_of_nonneg_right (antitone hν (X i) (radius_le t _)) (norm_nonneg _)).trans hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Sharp
end
