module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Limit
import Mathlib.Tactic.Linarith

/-! Exhaust the unbounded exterior, then slide the positive
interior rectangle to remove the remaining margin.
At fixed physical scales the finite and thin room estimates are
needed only eventually on the realizing rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room

open Set Real Filter MeasureTheory Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (above rectangle open_rectangle bounded_rectangle)
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy.Pulse (planeNet)
open Equator.Arm.Slot.Step.Jump
open Equator.Loop.Time
open Lower.Contact (test)
open scoped ENNReal Pointwise Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {M : Set ℂ → VonNeumannAlgebra H}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]
  {b : ℕ → Length.Band} {W D w h K : ℝ} {X Y B C : Set ℂ}

open Lower.Room (top_closure open_nonempty nested slide)
open Isolated
open UniqueCFT.Geometry.Pulse (open_above)

theorem far [TopologicalSpace.SeparableSpace H] (hprice : Price b t U) (hV : V ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal (planeNet N)) (hp : Pairs b Ω (planeNet N) t V)
    (he : Enlargement b Ω (planeNet N) t V)
    (hw : w ≤ W) (hh : h ≤ D) (hW : 0 < W) (hD : 0 < D)
    (hk : Fee b t U W D w h K)
    (hx : IsOpen X) (hX : Sweep.Window X) (hy : IsOpen Y) (hY : Sweep.Window Y)
    (hi : X ⊆ Flat.bar w h) (hxy : closure X ⊆ Y)
    (hsub : Y ⊆ rectangle (-W) W D) (hj : closure Y ⊆ C) (hc : closure C ⊆ above 0)
    (hf : FiniteInfo Ω (planeNet N Y) (planeNet N C).commutant) :
    mutualInfo Ω (planeNet N X) (planeNet N (closure (rectangle (-W) W D))ᶜ) -
      mutualInfo Ω (planeNet N Y) (planeNet N C).commutant ≤ K := by
  let P := rectangle (-W) W D
  let E := (closure P)ᶜ
  have hE : IsOpen E := isClosed_closure.isOpen_compl
  have hdis : Disjoint (closure X) (closure E) := by
    have h' : closure E ⊆ Pᶜ :=
      closure_minimal (compl_subset_compl.mpr subset_closure)
        (show IsOpen P from open_rectangle (-W) W D).isClosed_compl
    exact disjoint_compl_right.mono (hxy.trans hsub) h'
  have hfin := hp.unbounded hV hprice hΩ hm hx hX hE hdis
  let F : ℕ → Set ℂ := fun n => E ∩ ball 0 n
  have hF : Monotone F :=
    fun _ _ h => inter_subset_inter_right _ (ball_subset_ball (Nat.cast_le.mpr h))
  have ho (n : ℕ) : IsOpen (F n) := hE.inter isOpen_ball
  have hu : ⋃ n, F n = E := by
    simp only [F,← inter_iUnion, iUnion_ball_nat,inter_univ]
  have hi' := (Isolated.planeNet_openLimit N).inner hm.isotone hF ho hu Ω
  apply le_of_tendsto' ((hfin.tendsto_inner hΩ hi').sub_const _)
  intro n
  exact bounded hprice hV hΩ hm hp he hw hh hk hx hX hy hY (ho n)
    ⟨(ho n).measurableSet, isBounded_ball.subset inter_subset_right⟩ hi
    (disjoint_compl_left.mono inter_subset_left (top_closure hW hD))
    (hdis.mono_right (closure_mono inter_subset_left)) hxy hj hc hf

variable {W' D' : ℝ}

theorem charge [TopologicalSpace.SeparableSpace H] (hprice : Price b t U) (hV : V ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal (planeNet N)) (hr : PlanarRigid Ω (planeNet N))
    (hc : CircleCover (planeNet N) 1) (ho : Notch.Outer (planeNet N))
    (hp : Pairs b Ω (planeNet N) t V) (he : Enlargement b Ω (planeNet N) t V)
    (hw : w ≤ W) (hh : h ≤ D) (hW : 0 < W) (hD : 0 < D)
    (hW' : W < W') (hD' : D < D')
    (hk : Fee b t U W D w h K) :
    chargeAt Ω (planeNet N (above 0)).commutant (planeNet N (rectangle (-W') W' D')).commutant
      (planeNet N (rectangle (-w) w h)) ≤ ENNReal.ofReal K := by
  have hf := hp.exterior hV hprice hΩ hm ho
  have h₁ := open_nonempty (hW.trans hW') (hD.trans hD')
  have hb := bounded_rectangle (-w) w h
  refine charge_of_nested (vacuum hΩ) hm hc hf (planeNet_openLimit _)
    (open_rectangle _ _ _) hb (open_rectangle _ _ _) h₁
    (nested (hw.trans hW'.le) (hh.trans hD'.le)) (fun _ hz => hz.2.1)
    (open_above 0) ?_
  intro X Y C hx hy hC hn hxy hye hj hca
  have hys := (subset_closure.trans hye)
  have hy' := hb.subset hys
  have hx' := hy'.subset (subset_closure.trans hxy)
  obtain ⟨δ,hδ,ht'⟩ := down_inside hy hx' hxy
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hδ (sub_pos.mpr hD'))
  have hsi := ht' s hs (lt_min_iff.mp hs').1

  let P := rectangle (-W) W D
  let P' := rectangle (-W') W' D'
  let Z := down s X
  have hz := down_open s hx
  have hz' := hy'.subset (subset_closure.trans hsi)
  have hsub : Y ⊆ P := hys.trans (nested hw hh)
  have h₀ : IsOpen P := open_rectangle _ _ _
  have hout := ho (bounded_rectangle (-W) W D) (down_open s (open_rectangle _ _ _))
    (down_nonempty s h₁) (slide hW hD hW' hs (lt_min_iff.mp hs').2)
  have hle : (planeNet N (down s P')).commutant ≤ planeNet N (closure P)ᶜ :=
    (anti hout).trans_eq (VonNeumannAlgebra.commutant_commutant _)
  have hse : Disjoint (closure Z) (closure (closure P)ᶜ) :=
    disjoint_compl_right.mono (hsi.trans hsub)
      (closure_minimal (compl_subset_compl.mpr subset_closure) h₀.isClosed_compl)
  have hi := hp.unbounded hV hprice hΩ hm hz ⟨hz.measurableSet,hz'⟩ isClosed_closure.isOpen_compl hse
  have hi' : Z ⊆ Flat.bar w h := by
    intro z hZ
    have hz'' := hys (hsi (subset_closure hZ))
    exact ⟨abs_lt.mpr hz''.1,hz''.2.1.le,hz''.2.2⟩
  rw [← down_info hΩ hr hx hx' (open_rectangle _ _ _) (bounded_rectangle _ _ _) s]
  exact (sub_le_sub (hi.mutual_mono hΩ hle) le_rfl).trans
    (far hprice hV hΩ hm hp he hw hh hW hD hk hz ⟨hz.measurableSet,hz'⟩ hy
      ⟨hy.measurableSet,hy'⟩ hi' hsi hsub hj hca (hf Y C hy hy' hC hn hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room

open Set Real Filter MeasureTheory Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (above rectangle open_rectangle bounded_rectangle)
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy.Pulse (planeNet)
open Equator.Arm.Slot.Step.Jump
open Equator.Loop.Time
open Lower.Contact (test)
open scoped ENNReal Pointwise Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {M : Set ℂ → VonNeumannAlgebra H}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]
  {b : ℕ → Length.Band} {W D w h K : ℝ} {X Y B C : Set ℂ}

structure Bounds (b : ℕ → Length.Band) (t : ℕ → ℝ) (U : Ultrafilter ℕ) : Prop where
  large : ∀ {w h W D : ℝ}, 0 < w → 0 < h → w < W → h < D →
    ∃ K ≥ (0:ℝ), ∀ r : ℝ, 0 < r → Fee b t U (r*W) (r*D) (r*w) (r*h) K
  thin : ∀ {w W : ℝ}, 0 < w → w < W →
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ h : ℝ, 0 < h → h ≤ δ*W → ∀ r : ℝ, 0 < r →
      Fee b t U (r*W) (r*W) (r*w) (r*h) (K * (h/W)^(1/2:ℝ))

private theorem fee_shift {s r : ℝ}
    (hf : Fee b t U ((exp s*r)*W) ((exp s*r)*D) ((exp s*r)*w) ((exp s*r)*h) K) :
    Fee b (fun i => t i+s) U (r*W) (r*D) (r*w) (r*h) K := by
  simpa only [Fee,exp_add,mul_assoc] using hf

theorem Bounds.shift (a : Bounds b t U) (s : ℝ) : Bounds b (fun i => t i+s) U where
  large := by
    intro w h W D hw hh hW hD
    obtain ⟨K,hK,hk⟩ := a.large hw hh hW hD
    exact ⟨K,hK,fun r hr => fee_shift (hk _ (mul_pos (exp_pos s) hr))⟩
  thin := by
    intro w W hw hW
    obtain ⟨δ,K,hδ,hK,hk⟩ := a.thin hw hW
    exact ⟨δ,K,hδ,hK,fun h hh he r hr => fee_shift (hk h hh he _ (mul_pos (exp_pos s) hr))⟩

variable [TopologicalSpace.SeparableSpace H] (hprice : Price b t U)
    (hbound : Bounds b t U) (hV : V ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal (planeNet N)) (hr : PlanarRigid Ω (planeNet N))
    (hc : CircleCover (planeNet N) 1) (ho : Notch.Outer (planeNet N))
    (hp : Pairs b Ω (planeNet N) t V) (he : Enlargement b Ω (planeNet N) t V)

include hprice hbound hV hΩ hm hr hc ho hp he

theorem large (hw : 0 < w) (hh : 0 < h) (hW : w < W) (hD : h < D) :
    chargeAt Ω (planeNet N (above 0)).commutant (planeNet N (rectangle (-W) W D)).commutant
      (planeNet N (rectangle (-w) w h)) ≠ ⊤ := by
  obtain ⟨w',hw₀,hw₁⟩ := exists_between hW
  obtain ⟨h',hh₀,hh₁⟩ := exists_between hD
  obtain ⟨K,_,hk⟩ := hbound.large hw hh hw₀ hh₀
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (charge hprice hV hΩ hm hr hc ho hp he hw₀.le hh₀.le (hw.trans hw₀) (hh.trans hh₀)
      hw₁ hh₁ (by simpa only [one_mul] using hk 1 one_pos))

theorem thin (hw : 0 < w) (hW : w < W) {d e : ℕ → ℝ}
    (hd : Tendsto d atTop atTop) (h₀ : ∀ n, 0 < e n) (h₁ : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => chargeAt Ω (planeNet N (above 0)).commutant
      (planeNet N (rectangle (-W) W (d n))).commutant
      (planeNet N (rectangle (-w) w (e n)))) atTop (𝓝 0) := by
  obtain ⟨w',hw₀,hw₁⟩ := exists_between hW
  have hw' := hw.trans hw₀
  obtain ⟨δ,K,hδ,_,hk⟩ := hbound.thin hw hw₀
  have hv : Tendsto (fun n => e n / w') atTop (𝓝 0) := by
    simpa only [zero_div] using h₁.div_const w'
  have hv' := ENNReal.tendsto_ofReal
    ((hv.rpow_const_nhds_zero (show (0:ℝ) < 1/2 by norm_num)).const_mul K)
  rw [mul_zero,ENNReal.ofReal_zero] at hv'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hd.eventually (eventually_gt_atTop w'),h₁.eventually_lt_const hw',
    h₁.eventually_lt_const (mul_pos hδ hw')] with n hdn hen hδn
  apply charge hprice hV hΩ hm hr hc ho hp he hw₀.le hen.le hw' hw' hw₁ hdn
  simpa only [one_mul] using hk _ (h₀ n) hδn.le 1 one_pos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room
end
