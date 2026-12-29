module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Position
public import UniqueCFT.Entropy.Loop.Fillet.Mass
public import UniqueCFT.Entropy.Loop.Fillet.VelocityBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two moving pieces use translated fillet coordinates. Their
horizontal fluxes are determined by the corresponding vertical readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide

open Set Real MeasureTheory
open UniqueCFT.Entropy.Sweep.Shoulder.Fillet

private theorem shifted_slice {F H : ℝ → ℝ} {c : ℝ}
    (he : ∀ x, F (x+c) = H x) (hf : ∀ x ∉ Iio (0:ℝ), F x = 0)
    (hh : ∀ x ∉ Iio (0:ℝ), H x = 0) (hi : IntegrableOn H (Iio 0)) :
    IntegrableOn F (Iio 0) ∧ (∫ x in Iio 0, F x) = (∫ x in Iio 0, H x) ∧
      (∫ x in Iio 0, |F x|) = (∫ x in Iio 0, |H x|) := by
  have hp := measurePreserving_add_right (volume : Measure ℝ) c
  have hm := measurableEmbedding_addRight c
  have hH : Integrable H := (integrableOn_iff_integrable_of_support_subset
    (fun x hx => by by_contra h; exact hx (hh x h))).mp hi
  have hF : Integrable F := (hp.integrable_comp_emb hm).mp (by
    rwa [show F ∘ (fun x => x+c) = H from funext he])
  refine ⟨hF.integrableOn,?_,?_⟩
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf,
      setIntegral_eq_integral_of_forall_compl_eq_zero hh]
    simpa only [he] using (hp.integral_comp hm F).symm
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hf x hx,abs_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hh x hx,abs_zero])]
  simpa only [he] using (hp.integral_comp hm (fun x => |F x|)).symm

private theorem shifted_phase (s a x : ℝ) :
    normal s a (x+s*sin a) = phase s s a x := by
  unfold normal phase coord
  simp only [add_zero]
  rw [show x+s*sin a+s*sin a = x+(s+s)*sin a by ring]

theorem radial_slice {s L : ℝ} {G j : ℝ → ℝ} (hs : 0 < s)
    (hL : L ∈ Ioc 0 (1/2)) (h : Reading s s L (fun x => G (x+s*sin L)) j)
    (hj : IntegrableOn j (Ioi 0)) :
    IntegrableOn (fun x => radial s L x * G x) (Iio 0) ∧
      (∫ x in Iio 0, radial s L x * G x) = radiusWork s L j ∧
      (∫ x in Iio 0, |radial s L x * G x|) ≤ tan (L/2) * ∫ y in Ioi 0, |j y| := by
  have he (x : ℝ) : radial s L (x+s*sin L) = velS s s L x := by
    rw [radial,shifted_phase,velS]
  have hz (x : ℝ) (hx : -(s*sin L) ≤ x) : velS s s L x = 0 :=
    velS_right hs (Ioc_subset_Icc_self hL) hx
  obtain ⟨hi,hw⟩ := h.velS_integral hs hs hL hj
  obtain ⟨hi',hw',ha⟩ := shifted_slice (F := fun x => radial s L x * G x)
    (fun x => congrArg (· * G (x+s*sin L)) (he x))
    (fun x hx => by
      rw [show x = (x-s*sin L)+s*sin L by ring,he,hz _ (by linarith only [not_lt.mp hx]),
        zero_mul])
    (fun x hx => by
      rw [hz _ ((neg_nonpos.mpr (mul_nonneg hs.le (axis_angle_sin hL).le)).trans
        (not_lt.mp hx)),zero_mul]) hi
  exact ⟨hi',hw'.trans hw,ha.le.trans (h.abs_velS hs hs hL hj)⟩

theorem speed_slice {r X L t : ℝ} {G j : ℝ → ℝ} (hr : 0 < r) (hX : r ≤ X)
    (hL : L ∈ Ioc 0 (1/2)) (ht : t ∈ Ioo 0 L)
    (h : let a := L-t; Reading r r a (fun x => G (x+(r*sin a+jointX X L a))) j)
    (hj : IntegrableOn j (Ioi 0)) :
    IntegrableOn (fun x => speed r X L t x * G x) (Iio 0) ∧
      (∫ x in Iio 0, speed r X L t x * G x) = (X-r) * ∫ y in Ioi 0, j y ∧
      (∫ x in Iio 0, |speed r X L t x * G x|) = (X-r) * ∫ y in Ioi 0, |j y| := by
  let a := L-t
  let c := r*sin a+jointX X L a
  let k := (X-r)/(r+r)
  have ha : a ∈ Ioc 0 (1/2) := ⟨sub_pos.mpr ht.2,(sub_le_self _ ht.1.le).trans hL.2⟩
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr hX) (add_nonneg hr.le hr.le)
  have hkr : k*(r+r) = X-r := div_mul_cancel₀ _ (add_pos hr hr).ne'
  have hc : jointX X L a ≤ 0 := (joint_range (hr.trans_le hX) hL
    ⟨ha.1.le,sub_le_self _ ht.1.le⟩).1.2
  have he (x : ℝ) : speed r X L t (x+c) = k * velB r r a x := by
    have hx : x+c-jointX X L a = x+r*sin a := by dsimp only [c]; ring
    change (X-r)*sin (a-normal r a (x+c-jointX X L a)) /
      cos (normal r a (x+c-jointX X L a)) = k * velB r r a x
    rw [hx,shifted_phase,velB,← mul_div_assoc,← mul_assoc,hkr]
  have hz (x : ℝ) (hx : -(r*sin a) ≤ x) : velB r r a x = 0 :=
    velB_right hr (Ioc_subset_Icc_self ha) hx
  obtain ⟨hi,hw⟩ := h.velB_integral hr hr ha hj
  change IntegrableOn (fun x => velB r r a x * G (x+c)) (Iio 0) at hi
  obtain ⟨hi',hw',hab⟩ := shifted_slice (F := fun x => speed r X L t x * G x) (c := c)
    (fun x => by rw [he,mul_assoc])
    (fun x hx => by
      rw [show x = (x-c)+c by ring,he,hz _ (by dsimp only [c]; linarith only [not_lt.mp hx,hc]),
        mul_zero,zero_mul])
    (fun x hx => by
      rw [hz _ ((neg_nonpos.mpr (mul_nonneg hr.le (axis_angle_sin ha).le)).trans
        (not_lt.mp hx)),zero_mul,mul_zero]) (hi.const_mul k)
  refine ⟨hi',?_,?_⟩
  · rw [hw',integral_const_mul,hw,← mul_assoc,hkr]
  rw [hab]
  simp_rw [abs_mul k,abs_of_nonneg hk]
  rw [integral_const_mul,h.abs_velB hr hr ha hj,← mul_assoc,hkr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide
end
