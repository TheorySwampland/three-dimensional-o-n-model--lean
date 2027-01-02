module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Crop
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose one common transfer for an entire unit ball of local fields, its neighboring translations and the scalar. Move an exact sum of local translation differences through one calibrated cutoff, including its constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change

open Finset Filter Reference MeasureTheory
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Meet.Reading (positive project Hilbert record)
open Meet.Taylor (table)
open Recovery.Letter (Word)
open Chain.Scale.Report (distance distance_nonneg moment_le)
open Chain.Scale.Report.Gain.Interior (sharp sharp_change discarded_moment good discarded)
open Chain.Scale.Report.Gain.Carrier (Decays sharpen sharp_sum word_moment)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord partial_expand NormLE layers_tail)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed expand_one)
open Actual.Update (Layers)
open Actual.Reverse (Test normAt normAt_nonneg normAt_power)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {F : Layers A} {k J m n a : ℕ} {D C d y r : ℝ}
    (hp : ∀ L x, 0 < entries p L x) (hq : ∀ L x, 0 < entries q L x)
open Chain.Scale.Report.Gain.Carrier.Balance (crop move_inside expand_crop flow)
open Chain.Scale.Report.Gain.Carrier (lp_localize sharp_translate translated_mean)
open Meet.Restart.Layer (translate)
open StatisticalMechanics (move moveIndex)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Meet.Reading (Sample)
open UniqueCFT.Report
variable {N s : ℕ} {u : Site}

open Meet (PositiveScale depth)
open Actual.Residual (absorb_nat)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Balance (ApproxShifts slim_layers)
open Chain.Scale.Report.Gain.Carrier.Tier (lp_smul)
variable {I : Type} {l : Filter I} {z : I → ℝ}
    {hP : Homogeneous p} {hQ : Homogeneous q}

section

structure Common (hp : ∀ L x, 0 < entries p L x) (hP : Homogeneous p)
    (hQ : Homogeneous q) (k N : ℕ) (d ε : ℝ) : Prop where
  shift : ∀ {F : Layers A}, Decays p (2*k) d 1 F → ∀ u ∈ box 1,
    NormLE q k ε (through hp q N (translate hP u (summed p F)) -
      translate hQ u (summed q (sharpen p q F)))
  one : NormLE q k ε (through hp q N (Hilbert.tests p).one - (Hilbert.tests q).one)

variable {P Q : I → Letters A} (hP' : ∀ i, Homogeneous (P i)) (hQ' : ∀ i, Homogeneous (Q i))

include hP' hQ' in
set_option maxHeartbeats 1400000 in
theorem common (hy : PositiveScale l z) (hp' : ∀ i L x, 0 < entries (P i) L x)
    (hq' : ∀ i L x, 0 < entries (Q i) L x)
    (hne : ∀ n ≥ (2:ℕ), ∃ a : ℕ, ∀ᶠ i in l, Chain.Scale.Report.distance n a (P i) (Q i) ≤ z i)
    (hk : 2 ≤ k) (hd : 0 < d) (m : ℕ) :
    ∀ᶠ i in l, ∃ N, Common (hp' i) (hP' i) (hQ' i) k N d (z i^m) := by
  have hk' : 0 < k := by omega
  let J := (m+2)*k
  have hJ : 2 ≤ J := hk.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < m+2))
  obtain ⟨a,ha⟩ := hne (2*J) (by omega)
  obtain ⟨b,hb⟩ := hne J hJ
  obtain ⟨L,_,ht,hcut⟩ := Variation.choose_radius hy hd one_pos two_pos (m+1)
  have he := count hy L a (m+1) (by positivity : (0:ℝ) ≤ 4*3^J*1)
  have hf := power hy L b (m+1) (by positivity : (0:ℝ) ≤ 1*(2*3^J))
  filter_upwards [hcut,ha,hb,he,hf,hy.pos,ht.eventually_ge_atTop 1,
    absorb_nat hy (Nat.lt_succ_self m) 4] with i hcut ha hb he hf hp₀ hN h₄
  let N := depth z L i
  let n := N-1
  have hn : 1+n = N := by unfold n N; omega
  refine ⟨N,fun {F} hF u hu => ?_,?_⟩
  · refine (crop_pass (hp' i) (hq' i) (hP' i) (hQ' i) hk hd
      (hF.mono (by omega : k ≤ 2*k) le_rfl le_rfl) hu hn
      (by rw [mul_one]; exact hcut.2) ?_).mono h₄
    rw [← mul_assoc] at he
    refine (crop_norm (hp' i) (hq' i) (hP' i) (hQ' i) hd hF hk'
      (by omega : 0 < m+2) ha hu hn.le).trans (le_trans ?_ he)
    have hv : n+1 ≤ depth z L i+1 := by change n+1 ≤ N+1; omega
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (by positivity))
      zero_le_one) (by positivity)
  rw [← expand_one (P i) (box N),through_word,← expand_one (Q i) (box N)]
  have hu := constant_loss (hq' i) hk' (by omega : 0 < m+2) hb (show |(1:ℝ)| ≤ 1 by simp) N
  exact (norm_sub (hu.trans hf)).mono ((le_mul_of_one_le_left (pow_pos hp₀ _).le
    (by norm_num : (1:ℝ) ≤ 4)).trans h₄)

end

section

variable {ε : ℝ} {hp₀ : ∀ L x, 0 < entries p L x}

theorem Common.origin (h : Common hp₀ hP hQ k N d ε) (hF : Decays p (2*k) d 1 F) :
    NormLE q k ε (through hp₀ q N (summed p F) - summed q (sharpen p q F)) := by
  simpa only [Meet.Restart.Layer.translate_zero,ContinuousLinearMap.id_apply] using
    h.shift hF 0 (by rw [Critical.mem_box_norm];simp)

set_option maxHeartbeats 1400000 in
theorem Common.flow_error (h : Common hp₀ hP hQ k N d ε) (hk : 1 ≤ k)
    (G : ↥(box 1) → Layers A) (hG : ∀ u, Decays p (2*k) d 1 (G u)) :
    NormLE q k ((box 1).card*(ε+ε))
      (through hp₀ q N (flow hP (fun u => summed p (G u))) -
        flow hQ (fun u => summed q (sharpen p q (G u)))) := by
  rw [flow,flow,map_sum,← sum_sub_distrib]
  have ht (u : ↥(box 1)) : NormLE q k (ε+ε)
      (through hp₀ q N (translate hP u.val (summed p (G u)) - summed p (G u)) -
        (translate hQ u.val (summed q (sharpen p q (G u))) - summed q (sharpen p q (G u)))) := by
    rw [map_sub,sub_sub_sub_comm]
    exact (h.shift (hG u) u.val u.property).sub (h.origin (hG u)) hk
  have hs := NormLE.sum univ hk (fun u _ => ht u)
  rw [card_univ,Fintype.card_coe] at hs
  exact hs

include hp in
theorem scalar_price (hd : 0 < d) (hk : 2 ≤ k)
    (hF : Decays p (2*k) d 1 F) (G : ↥(box 1) → Layers A)
    (hG : ∀ u, Decays p (2*k) d 1 (G u))
    (he : summed p F = r • (Hilbert.tests p).one + flow hP (fun u => summed p (G u))) :
    |r| ≤ 1 + (box 1).card*(1+1:ℝ) := by
  have ht {H : Layers A} (ha : Decays p (2*k) d 1 H) : NormLE p k 1 (summed p H) := by
    simpa only [range_zero,sum_empty,sub_zero,Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero,
      mul_one] using layers_tail hk hd (ha.mono (by omega : k ≤ 2*k) le_rfl le_rfl) 0
  have h := NormLE.sum univ (by omega : 1 ≤ k) (fun u _ =>
    ((ht (hG u)).shift hP u.val).sub (ht (hG u)) (by omega))
  rw [card_univ,Fintype.card_coe] at h
  have hw := (ht hF).sub h (by omega)
  rw [he,flow,add_sub_cancel_right] at hw
  exact constant_size hp (by omega) hw

def feeShift := 1 + (1 + (box 1).card*(1+1:ℝ) + (box 1).card*2)

include hq in
theorem Common.shifts (h : Common hp₀ hP hQ k N d ε)
    (hd : 0 < d) (hk : 2 ≤ k) (hF : Decays p (2*k) d 1 F)
    (hf : Shifts hP (2*k) d 1 (summed p F)) :
    ApproxShifts hQ hq k d 4 (feeShift*ε) (summed q (sharpen p q F)) := by
  obtain ⟨a,G,hG,he⟩ := hf
  have ha := scalar_price hp₀ hd hk hF G hG (hP := hP) he
  have hε := lpNorm_nonneg.trans h.one.2
  refine ⟨a,fun u => summed q (sharpen p q (G u)),fun u => ?_,?_⟩
  · exact (slim_layers hq hk hd (sharpen_decays hp₀ hq (by omega)
      ((hG u).mono (by omega : k ≤ 2*k) le_rfl le_rfl))).mono le_rfl (by norm_num)
  have h₁ : NormLE q k ((1 + (box 1).card*(1+1:ℝ))*ε) (a • through hp₀ q N
      (Hilbert.tests p).one - a • (Hilbert.tests q).one) := by
    rw [← smul_sub]
    exact NormLE.mono (lp_smul h.one a) (mul_le_mul_of_nonneg_right ha hε)
  have h₂ := (h.origin hF).reverse
  change summed p F = _ + flow hP (fun u => summed p (G u)) at he
  rw [he,map_add,map_smul] at h₂
  have h₃ := h₁.add (h.flow_error (by omega) G hG) (by omega)
  rw [← add_sub_add_comm] at h₃
  exact (h₂.chain h₃ (by omega)).mono (le_of_eq (by unfold feeShift; ring))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change
end
