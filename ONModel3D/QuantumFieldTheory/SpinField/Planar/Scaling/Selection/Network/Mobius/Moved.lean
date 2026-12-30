module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Dilate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The common price of all conformal images of a table. For one table it is
finite, because the distortion on a ball is bounded and prices do not
change under dilations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric Matrix
open Critical.Interaction (UnitTwoPoint)
open Stress (Tensor)
open Stress.Geometry (radius_smul)
open Current.Multiple (norm_le_radius)
open Collision.Ring (radius_le_two_norm)
open Equator.Rigid (normalizedKernel)
open scoped Topology

/-- Follow a motion by a dilation. -/
def Motion.dilate (h : Motion) (t : ℝ) (ht : 0 < t) : Motion where
  base := t • h.base
  pole := h.pole
  scale := t * h.scale
  pos := mul_pos ht h.pos
  frame := h.frame
  orth := h.orth

theorem Motion.dilate_map (h : Motion) {t : ℝ} (ht : 0 < t) (x : Point 2) :
    (h.dilate t ht).map x = t • h.map x := by
  unfold Motion.map Motion.dilate
  rw [smul_add,smul_smul]

theorem Motion.dilate_weight (h : Motion) {t : ℝ} (ht : 0 < t) (x : Point 2) :
    (h.dilate t ht).weight x = t * h.weight x := mul_div_assoc _ _ _

theorem Far.relax {h : Motion} {c : Point 2} {r κ κ' r' : ℝ} (hf : Far h c r κ) (hr : 0 < r') (hκ : 64 ≤ κ')
    (h' : κ' * r' ≤ κ * r) : Far h c r' κ' := ⟨hr,hκ,h'.trans hf.far⟩

theorem weight_power {w Δ : ℝ} (hw : 0 < w) (h₁ : w ≤ 2) (h₂ : 1 ≤ 2*w) : |w^Δ| ≤ 2^|Δ| := by
  rw [abs_of_pos (Real.rpow_pos_of_pos hw _)]
  rcases le_total 0 Δ with h | h
  · rw [abs_of_nonneg h]
    exact Real.rpow_le_rpow hw.le h₁ h
  · rw [abs_of_nonpos h,← inv_inv w,Real.inv_rpow (inv_nonneg.mpr hw.le),← Real.rpow_neg
      (inv_nonneg.mpr hw.le)]
    refine Real.rpow_le_rpow (inv_nonneg.mpr hw.le) ?_ (neg_nonneg.mpr h)
    rw [inv_le_comm₀ hw two_pos]
    linarith only [h₂]

namespace Table

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M N r Δ : ℝ} {S T : Table} {c : Point 2}

theorem act_dilate (h : Motion) {t : ℝ} (ht : 0 < t) (hT : T ∈ Clean (Ball c r))
    (hf : Far h c r 64) : act Δ (h.dilate t ht) T = stretch Δ t (act Δ h T) := by
  rw [stretch,act,act,push_push]
  refine push_congr hT (fun x _ => h.dilate_map ht x) fun x hx => ?_
  rw [h.dilate_weight,mul_comm t,Real.mul_rpow (Motion.weight_pos (hf.apart hx)).le ht.le]

theorem act_inside (h : Motion) (hT : T ∈ Clean (Ball c r)) (hf : Far h c r 64)
    (h₀ : h.map c = 0) : act Δ h T ∈ Clean (ball 0 (2*(h.weight c * r))) := by
  refine clean_mono ?_ (clean_act h hT hf.pole_off)
  rintro _ ⟨x,hx,rfl⟩
  have := hf.image hx
  rw [h₀,sub_zero] at this
  exact mem_ball_zero_iff.mpr ((norm_le_radius _).trans_lt this)

/-- The common price of all conformal images of a table in the ball around
`c` of radius `r`. The pole stays far from the ball. The radius of the
wall moves with the local dilation factor. -/
def Moved (hν : IsFreeBoundaryState betaChi ν) (F : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (Δ : ℝ) (T : Table) (c : Point 2) (r M : ℝ) : Prop :=
  ∀ h : Motion, h.map c = 0 → Far h c r 1024 →
    Priced hν F p Q (act Δ h T) (2*(h.weight c * r)) M

variable {hν : IsFreeBoundaryState betaChi ν}

theorem Moved.mono (h : Moved hν F p Q Δ T c r M) (hM : M ≤ N) : Moved hν F p Q Δ T c r N :=
  fun k h₀ hf => (h k h₀ hf).mono hM

theorem Moved.add (hS : Moved hν F p Q Δ S c r M) (hT : Moved hν F p Q Δ T c r N) :
    Moved hν F p Q Δ (S+T) c r (M+N) := fun k h₀ hf => by
  rw [map_add]
  exact (hS k h₀ hf).add (hT k h₀ hf)

theorem Moved.smul (hT : Moved hν F p Q Δ T c r M) (a : ℝ) :
    Moved hν F p Q Δ (a • T) c r (|a| * M) := fun k h₀ hf => by
  rw [map_smul]
  exact (hT k h₀ hf).smul a

theorem Moved.zero : Moved hν F p Q Δ 0 c r 0 := fun k _ _ m ε hε => by
  refine .of_forall fun i => ?_
  have h : Stress.Fixed.prediction (0 : Stress.Fixed.Observable) (m.radius i) = 0 := by
    have := Stress.Fixed.prediction_smul 0 (0 : Stress.Fixed.Observable) (m.radius i)
    simpa only [zero_smul,abs_zero,zero_mul] using this
  rw [map_zero,Mesh.read,sample_zero,h]
  linarith only [hε]

/-- It suffices to bound the images which are isometric at the center. -/
theorem moved_of_unit_fixed (hS : IsRawField F) (hp : p ≠ 0) (hw : ∀ t, Equator.Orbit.timeAct p t Q = Q)
    (hQ : Q ∈ clusterLaws ν F p) (hU : UnitTwoPoint (normalizedKernel Q) Δ)
    (hT : T ∈ Clean (Ball c r))
    (h : ∀ k : Motion, k.map c = 0 → k.weight c = 1 → Far k c r 1024 →
      Priced hν F p Q (act Δ k T) (2*r) M) : Moved hν F p Q Δ T c r M := by
  intro k h₀ hf
  have hf' : Far k c r 64 := hf.relax hf.size le_rfl (by linarith only [hf.size])
  have ht : 0 < k.weight c := Motion.weight_pos hf.center
  let k' := k.dilate (k.weight c)⁻¹ (inv_pos.mpr ht)
  have hf₁ : Far k' c r 1024 := ⟨hf.size,hf.factor,hf.far⟩
  have hf₂ : Far k' c r 64 := ⟨hf.size,hf'.factor,hf'.far⟩
  have h₁ : k'.map c = 0 := by rw [k.dilate_map,h₀,smul_zero]
  have h₂ : k'.weight c = 1 := by rw [k.dilate_weight,inv_mul_cancel₀ ht.ne']
  have he : act Δ k T = stretch Δ (k.weight c) (act Δ k' T) := by
    rw [← act_dilate k' ht hT hf₂]
    refine push_congr hT (fun x _ => ?_) fun x _ => ?_
    · rw [k'.dilate_map,k.dilate_map,smul_inv_smul₀ ht.ne']
    · rw [k'.dilate_weight,k.dilate_weight,mul_inv_cancel_left₀ ht.ne']
  have hin := act_inside (Δ := Δ) k' hT hf₂ h₁
  rw [h₂,one_mul] at hin
  rw [he,show 2*(k.weight c * r) = k.weight c * (2*r) by ring]
  exact (h k' h₁ h₂ hf₁).stretch_of_fixed hν hS hp hw hQ hU (mul_pos two_pos hf.size) ht hin

/-- Every clean table in a ball has a common price for all its images. -/
theorem moved_exists_of_fixed (hS : IsRawField F) (hp : p ≠ 0) (hw : ∀ t, Equator.Orbit.timeAct p t Q = Q)
    (hQ : Q ∈ clusterLaws ν F p) (hU : UnitTwoPoint (normalizedKernel Q) Δ)
    (hT : T ∈ Clean (Ball c r)) : ∃ M : ℝ, Moved hν F p Q Δ T c r M := by
  classical
  refine clean_induction (p := fun T => ∃ M : ℝ, Moved hν F p Q Δ T c r M) hT (fun s hs hi => ?_)
    ⟨0,Moved.zero⟩ (fun S T ⟨M,h₁⟩ ⟨N,h₂⟩ => ⟨M+N,h₁.add h₂⟩)
    (fun a T ⟨M,h⟩ => ⟨|a| * M,h.smul a⟩)
  by_cases hr : 0 < r
  swap
  · exact ⟨0,fun k _ hf => (hr hf.size).elim⟩
  obtain ⟨δ,r',hδ,hr',h₁,h₂,h₃⟩ : ∃ δ r' : ℝ, 0 < δ ∧ 0 < r' ∧ 2*r' + 4*δ < 2*r ∧
      (∀ v ∈ s, v.2 ∈ Ball c r') ∧ ∀ v ∈ s, ∀ w ∈ s, v ≠ w → 80*δ < radius (v.2 - w.2) := by
    have small (a d : ℝ) (hd : 0 < d) : ∀ᶠ δ : ℝ in 𝓝[>] 0, a*δ < d := by
      have hc : Tendsto (fun δ : ℝ => a*δ) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using ((continuous_const_mul a).tendsto 0).mono_left nhdsWithin_le_nhds
      exact hc.eventually_lt_const hd
    have h₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ v ∈ s, ∀ w ∈ s, v ≠ w → 80*δ < radius (v.2 - w.2) := by
      refine (Finset.eventually_all s).mpr fun v hv => (Finset.eventually_all s).mpr fun w hw => ?_
      by_cases h : v = w
      · exact .of_forall fun _ hn => (hn h).elim
      exact (small 80 _ (Stress.Geometry.radius_pos (sub_ne_zero.mpr fun he =>
        h (hi hv hw he)))).mono fun _ h _ => h
    have h₂ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ v ∈ s, radius (v.2 - c) + 3*δ < r := by
      refine (Finset.eventually_all s).mpr fun v hv => ?_
      have hv' : radius (v.2 - c) < r := hs v hv
      exact (small 3 _ (sub_pos.mpr hv')).mono fun δ h => by linarith only [h]
    obtain ⟨δ,h₁,h₂,h₃,hδ⟩ := (h₁.and (h₂.and ((small 3 r hr).and self_mem_nhdsWithin))).exists
    have hδ' : 0 < δ := hδ
    refine ⟨δ,r-3*δ,hδ',by linarith only [h₃],by linarith only [hδ'],fun v hv => ?_,h₁⟩
    have := h₂ v hv
    change radius (v.2 - c) < r - 3*δ
    linarith only [this]
  obtain ⟨A,hA,hb⟩ := word_priced hν hS hp hQ hδ
  refine ⟨(2^|Δ|)^s.card * A^s.card,moved_of_unit_fixed hS hp hw hQ hU (clean_word hs hi)
    fun k h₀ hk hf => ?_⟩
  have hf' : Far k c r 64 := hf.relax hf.size le_rfl (by linarith only [hf.size])
  have hf₁ : Far k c r' 64 := hf.relax hr' le_rfl (by nlinarith only [h₁,hδ,hf.size])
  have hinj : Set.InjOn k.map (Ball c r) := fun x hx y hy he =>
    Motion.injective (hf'.apart hx) (hf'.apart hy) he
  rw [act,push_word _ hinj hs]
  have hcard : (s.image (Prod.map id k.map)).card = s.card :=
    Finset.card_image_of_injOn fun v hv w hw he => Prod.ext (Prod.ext_iff.mp he).1
      (hinj (hs v hv) (hs w hw) (Prod.ext_iff.mp he).2)
  have hword := hb (s.image (Prod.map id k.map)) (mul_pos two_pos hr) (fun v hv w hw hne => ?_)
    fun v hv => ?_
  · refine (hword.smul _).mono ?_
    rw [hcard,Finset.abs_prod]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hA _)
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun v hv => ?_
    have hu := hf'.weight_upper (hs v hv)
    have hl := hf'.weight_lower (hs v hv)
    rw [hk] at hu hl
    exact weight_power (Motion.weight_pos (hf'.apart (hs v hv))) (by linarith only [hu]) hl
  · obtain ⟨v,hv',rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨w,hw',rfl⟩ := Finset.mem_image.mp hw
    have hne' : v ≠ w := fun he => hne (he ▸ rfl)
    have hsep := hf'.separate (hs v hv') (hs w hw')
    rw [hk,one_mul] at hsep
    have h₄ := h₃ v hv' w hw' hne'
    have h₅ := radius_le_two_norm (k.map v.2 - k.map w.2)
    change 20*δ < dist (k.map v.2) (k.map w.2)
    rw [dist_eq_norm]
    change radius (k.map v.2 - k.map w.2) ≤ _ at h₅
    linarith only [hsep,h₄,h₅]
  · obtain ⟨v,hv',rfl⟩ := Finset.mem_image.mp hv
    have := hf₁.image (h₂ v hv')
    rw [h₀,sub_zero,hk,one_mul] at this
    change ‖k.map v.2‖ + 4*δ < 2*r
    linarith only [this,norm_le_radius (k.map v.2),h₁]

theorem moved_of_unit (hS : IsRawField F) (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν F p)
    (hQ : Q ∈ clusterLaws ν F p) (hU : UnitTwoPoint (normalizedKernel Q) Δ)
    (hT : T ∈ Clean (Ball c r))
    (h : ∀ k : Motion, k.map c = 0 → k.weight c = 1 → Far k c r 1024 →
      Priced hν F p Q (act Δ k T) (2*r) M) : Moved hν F p Q Δ T c r M :=
  moved_of_unit_fixed (hν := hν) hS hp (hw.fixed hν hS hp hQ) hQ hU hT h

theorem moved_exists (hS : IsRawField F) (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν F p)
    (hQ : Q ∈ clusterLaws ν F p) (hU : UnitTwoPoint (normalizedKernel Q) Δ)
    (hT : T ∈ Clean (Ball c r)) : ∃ M : ℝ, Moved hν F p Q Δ T c r M :=
  moved_exists_of_fixed (hν := hν) hS hp (hw.fixed hν hS hp hQ) hQ hU hT

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
