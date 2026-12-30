module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The reference table of a large cube. The logarithmic test
and every individual exceptional site are charged before choosing
a stage of the clump test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset Reference
open Recovery.Letter (Word)
open Meet.Reading (record)
open Real (log sqrt)
open scoped Classical

theorem absorb_power (C u v : ℝ) (hu : u < v) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ d : ℝ, 0 < d → d ≤ δ → C * d^v ≤ d^u := by
  obtain ⟨δ,hδ,hδ',h⟩ := absorb_log C 0 (sub_pos.mpr hu)
  refine ⟨δ,hδ,hδ',fun d hd hd' => ?_⟩
  have ht := h _ hd hd'
  rw [pow_zero, mul_one, Real.rpow_sub hd, ← mul_div_assoc,
    div_le_one (Real.rpow_pos_of_pos hd _)] at ht
  exact ht

private theorem bulk_bound (C : ℝ) (hC : 0 ≤ C) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ d : ℝ, 0 < d → d ≤ δ → ∀ V : ℝ, V ≤ C*d^(-(1/10:ℝ)) →
      4*d^(1/30:ℝ) + V*sqrt d + d ≤ d^(1/40:ℝ) ∧
      4*d + 5*V*(2*d^(3/8:ℝ)) ≤ d^(1/5:ℝ) := by
  obtain ⟨δ,hδ,hδ',h⟩ := absorb_power (5+C) (1/40) (1/30) (by norm_num)
  obtain ⟨γ,hγ,_,h'⟩ := absorb_power (4+10*C) (1/5) (11/40) (by norm_num)
  refine ⟨min δ γ, lt_min hδ hγ, (min_le_left _ _).trans hδ', ?_⟩
  intro d hd hd' V hV
  obtain ⟨hdδ,hdγ⟩ := le_min_iff.mp hd'
  have hd₁ := hdδ.trans hδ'
  have hh {r : ℝ} (hr : r ≤ 1) : d ≤ d^r :=
    (Real.rpow_one d).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hd hd₁ hr)
  have hv (k : ℝ) : V*d^k ≤ C*d^(-(1/10:ℝ)+k) := by
    rw [Real.rpow_add hd, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hV (Real.rpow_nonneg hd.le _)
  constructor
  · rw [Real.sqrt_eq_rpow]
    have h₁ := (hv (1/2)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd₁
        (by norm_num : (1/30:ℝ) ≤ -(1/10:ℝ)+1/2)) hC)
    linarith only [h₁, hh (by norm_num : (1/30:ℝ) ≤ 1), h _ hd hdδ]
  have h₂ := hv (3/8)
  rw [show -(1/10:ℝ)+3/8 = 11/40 by norm_num] at h₂
  linarith only [h₂, hh (by norm_num : (11/40:ℝ) ≤ 1), h' _ hd hdγ]

theorem bulk_screen (C : ℝ) (J : ℕ) (hC : 0 ≤ C) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ d : ℝ, 0 < d → d ≤ δ →
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {p q : ℕ → Letters A} {K k j m r n R : ℕ} {N θ η E u c : ℝ} {T : Word A m → ℝ},
      (∀ S x, 0 < entries (p 0) S x) → (∀ S x, 0 < entries (q 0) S x) →
      ((box n).card : ℝ) ≤ C*d^(-(1/10:ℝ)) → N ≤ C*(1-log d)^J*d^(-(1/10:ℝ)) →
      Cover p q j K (record (p 0) (q 0) (box R)) N (d^6) u c k →
      (∀ i ≤ K, (record (p i) (q i) (box j)).moment 2 ≤ C*(1-log d)^J*d^2) →
      Signed (p 0) (q 0) m r n R 4 θ (signedSum T n) η E → η ≤ d →
      (∀ i ∈ box n, both (p 0) (q 0) (box R) (fault (p 0) (q 0) T θ (sqrt d) i) ≤ 2*d^(3/8:ℝ)) →
      ∃ O N' : Set (Word A R), Screen (p 0) (q 0) T θ (sqrt d) (d^(1/40:ℝ)) r n O N' ∧
        both (p 0) (q 0) (box R) O ≤ d^(1/5:ℝ) ∧ both (p 0) (q 0) (box R) N' ≤ 6*E := by
  obtain ⟨δ,hδ,hδ',hb⟩ := bulk_bound C hC
  obtain ⟨γ,hγ,_,hq⟩ := absorb_log C J (by norm_num : (0:ℝ) < 1/60)
  obtain ⟨μ,hμ,_,hm⟩ := absorb_log 40 0 (by norm_num : (0:ℝ) < 1/60)
  refine ⟨min δ (min γ μ), by positivity, (min_le_left _ _).trans hδ', ?_⟩
  intro d hd hd' A _ _ _ _ p q K k j m r n R N θ η E u c T hp hq' hv hn hcov hlocal hs hη hf
  obtain ⟨hdδ,hrest⟩ := le_min_iff.mp hd'
  obtain ⟨hdγ,hdμ⟩ := le_min_iff.mp hrest
  have hx : d^(1/60:ℝ) ≤ 1/40 := by
    have h := hm d hd hdμ
    rw [pow_zero, mul_one] at h
    linarith only [h]
  have hlog := cover_log hcov hd hx (hq d hd hdγ) hn hlocal
  have hu : 4*d^(1/30:ℝ) ≤ log 2 := by
    have ht := (Real.rpow_le_rpow_of_exponent_ge hd (hdδ.trans hδ')
      (by norm_num : (1/60:ℝ) ≤ 1/30)).trans hx
    have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    linarith only [hl, ht]
  obtain ⟨O,N',he,hO,hN⟩ := hs.screen hp hq' hu hf
  obtain ⟨hl,hv'⟩ := hb d hd hdδ _ hv
  refine ⟨O,N',⟨he.ring,he.inner,?_⟩,?_,hN⟩
  · intro x ho hn' ht
    exact (he.reliable x ho hn' ht).mono (by linarith only [hl,hη])
  linarith only [hO, hlog, hv']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
