module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Reduce

/-! The induction on the number of thermal labels. The constants
grow with the fixed cutoff and remain uniform in the volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction

open Cumulant Forest Finset Filter MeasureTheory Prediction NonGaussian
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R K k m : ℕ} {a H U L c C B η : ℝ}

theorem advance (hν : IsFreeBoundaryState betaChi ν)
    (hR : 0 < R) (ha : 0 ≤ a) (hc : 0 < c)
    (hw : ∀ l ≥ k, Cost betaChi (box (4*l)) (box l) (cubeWall (4*l)) c)
    (hC : 1 ≤ C) (hcH : c*H ≤ C) (hU : U ≤ C) (hL : 0 ≤ L) (hLC : L ≤ C)
    (hl : Local ν T M R K k a H) (hu : Single ν T M R K a U) (h : Low ν T M R m a L)
    (hk : 0 < k) (hB : 1 ≤ B) (hb : 64 * (k : ℝ) ≤ B) (hη : 0 < η)
    (ht : (B+2)^(2*m) * η < 1) (hm : 0 < m) (hmK : m+1 ≤ K) :
    Low ν T M R (m+1) a (count K * fee k η a C) := by
  have hf := fee_pos k η a (zero_lt_one.trans_le hC)
  have hf' : C ≤ fee k η a C :=
    le_mul_of_one_le_right (zero_le_one.trans hC)
      (Real.one_le_exp_iff.mpr (mul_nonneg ha (height_nonneg ..)))
  intro J _ _ x₀ A hn hA
  refine Induction.step hL (hLC.trans (hf'.trans (le_mul_of_one_le_left hf.le (count_one K)))) h
    (fun {I} _ _ _ hi x => ?_) x₀ A hn hA
  obtain ⟨D,hd⟩ := diameter x
  obtain ⟨r,hr⟩ := near_exists hd.pos hm x
  obtain ⟨g,hs⟩ := group_exists hr hm hB hη ht
  exact all_bound hR ha hf hd hi hmK hs fun _ hq =>
    term_bound hν hR ha hc hw hC hcH hU hL hLC hl hu h hk hB hb hη hd hm (by omega)
      hi hr hs hq

theorem low (hν : IsFreeBoundaryState betaChi ν) (ha : 0 ≤ a) (hc : 0 < c)
    (hk : 0 < k) (hw : ∀ l ≥ k, Cost betaChi (box (4*l)) (box l) (cubeWall (4*l)) c)
    (hl : ∀ᶠ R in atTop, Local ν T M R K k a H)
    (hu : ∀ᶠ R in atTop, Single ν T M R K a U) (hK : 0 < K) :
    ∃ C ≥ (0:ℝ), ∀ᶠ R in atTop, Low ν T M R K a C := by
  suffices ∀ l ≥ 1, l ≤ K → ∃ C ≥ (0:ℝ), ∀ᶠ R in atTop, Low ν T M R l a C from
    this K hK le_rfl
  intro l hl'
  induction l,hl' using Nat.le_induction with
  | base => exact fun _ => ⟨1,zero_le_one,Eventually.of_forall fun _ => first ν T M _ a⟩
  | succ m hm ih =>
    intro hmk
    obtain ⟨L,hL,h⟩ := ih (by omega)
    let C := max 1 (max (c*H) (max U L))
    have hC : 1 ≤ C := le_max_left ..
    have hcH : c*H ≤ C := (le_max_left ..).trans (le_max_right ..)
    have hU : U ≤ C := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
    have hLC : L ≤ C := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
    let B := 64 * (k:ℝ)
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
    have hb : 1 ≤ B := by unfold B; linarith only [hk']
    let η := (1/2) / (B+2)^(2*m)
    have hη : 0 < η := by unfold η; positivity
    have ht : (B+2)^(2*m) * η < 1 := by
      unfold η
      rw [mul_div_cancel₀ _ (by positivity : (B+2)^(2*m) ≠ 0)]
      norm_num
    refine ⟨count K * fee k η a C, mul_nonneg (zero_le_one.trans (count_one K))
      (fee_pos _ _ _ (zero_lt_one.trans_le hC)).le,?_⟩
    filter_upwards [eventually_gt_atTop 0,hl,hu,h] with R hR h₁ h₂ h₃
    exact advance hν hR ha hc hw hC hcH hU hL hLC h₁ h₂ h₃ hk hb le_rfl hη ht hm hmk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction
