module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Rise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction

/-! Induct on the cutoff before passing to all orders. At each step
the lower-order coarse prediction suffices for all the detached
cumulants. The sharp induction is needed only on residual groups. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Critical Cumulant Forest Prediction Finset Filter MeasureTheory NonGaussian
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {f : RealTest} {s : Set ℝ} {c C W : ℝ} {k₀ : ℕ}

theorem sharp (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hs : Unit.OnClusters ν S f s) (he : ∀ e ∈ s, e < 11/4)
    (hW : Control ν (11/4) W) (hc : 0 < c)
    (hcost : ∀ᶠ l in atTop, Cost betaChi (box (4*l)) (box l) (cubeWall (4*l)) c)
    (hC : 0 < C) (hflow : Flow ν k₀ C) (M : ℕ) (K : ℕ) (hK : 1 ≤ K) :
    ∃ k ≥ 2, k₀ ≤ k ∧
      (∀ l ≥ k, Cost betaChi (box (4*l)) (box l) (cubeWall (4*l)) c) ∧
      ∃ H ≥ (0:ℝ), ∀ᶠ R in atTop, Sharp ν (Unit.T ν) M R K k (11/4) H := by
  have ha : (0:ℝ) ≤ 11/4 := by norm_num
  obtain ⟨U,hU,hu⟩ := point hν
  have hU' := zero_le_one.trans hU
  induction K,hK using Nat.le_induction with
  | base =>
    obtain ⟨l,hl⟩ := eventually_atTop.mp hcost
    let k := max 2 (max l k₀)
    have hk : 2 ≤ k := le_max_left ..
    have hl' : l ≤ k := (le_max_left ..).trans (le_max_right ..)
    have h₀ : k₀ ≤ k := (le_max_right ..).trans (le_max_right ..)
    let H := loss c C * (U * (W * mark k (11/4) 1))
    have hH : 0 ≤ H := mul_nonneg (loss_pos C hc).le
      (mul_nonneg hU' (mul_nonneg (zero_le_one.trans hW.one) (Real.exp_pos _).le))
    refine ⟨k,hk,h₀,fun _ h => hl _ (hl'.trans h),H,hH,?_⟩
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact base hν hR ha hU' (hu M R 1 hR) hW hk hc (hl k hl') hC hflow h₀
  | succ m hm ih =>
    obtain ⟨k,hk,h₀,hw,H,hH,h⟩ := ih
    have hk' : 0 < k := by omega
    have hloc : ∀ᶠ R in atTop, Local ν (Unit.T ν) M R m k (11/4) (H*W) := by
      filter_upwards [h,eventually_gt_atTop 0] with R h hR
      exact h.local hν hR ha hk' hH hW
    obtain ⟨V,_,hv⟩ := single_unit hν hS hf hs he
    obtain ⟨L,hL,hl⟩ := Induction.low (U := V) hν ha hc hk' hw hloc
      ((eventually_gt_atTop 0).mono fun _ hR => hv M _ m hR) hm
    let b := 64*k
    have hb : k ≤ b+1 := by unfold b; omega
    let Y := ((b:ℝ)+2)^(2*m)
    have hy : 1 ≤ Y := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) b])
    let η := (1/2)/Y
    have hη : 0 < η := by unfold η; positivity
    have hη' : η ≤ 1 := (div_le_self (by norm_num) hy).trans (by norm_num)
    have ht : ((b:ℝ)+2)^(2*m) * η < 1 := by
      change Y * ((1/2)/Y) < 1
      rw [mul_div_cancel₀ _ (by positivity : Y ≠ 0)]
      norm_num
    let J := loss c C * outerCost m k b η (11/4) W c H U L
    refine ⟨b+1,hk.trans hb,h₀.trans hb,fun _ h => hw _ (hb.trans h),
      max H J,hH.trans (le_max_left ..),?_⟩
    filter_upwards [h,hl,eventually_gt_atTop 0] with R h hlow hR
    have hfull : Full ν (Unit.T ν) M R (m+1) (b+1) (11/4) J :=
      rise hν hR ha hc hH hU' hL hw hW hC hflow h₀ hm hk' le_rfl hη hη' ht h
        (hu M R (m+1) hR) hlow
    apply extend_order (h.enlarge hν hR hk' hb (le_max_left H J))
    intro I _ _ _ hi x q _ flag j z n hn hd
    obtain ⟨t,ht',hp⟩ := hfull hi x q flag j z n hn hd
    exact ⟨t,ht',hp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)
      (price_pos hν hR (Nat.succ_pos b |>.trans_le hn) _).le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
