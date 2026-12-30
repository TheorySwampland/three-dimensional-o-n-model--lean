module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Central inversion from one tangential sector. The control of the odd
tests in this sector gives the same powers for all inversion-odd tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report
open Critical MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open Stress.Fixed.Construction.Displacement.Odd
open scoped Topology

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable}
    {r s : ℕ} {P : Parity} {A B q θ : ℝ}

private theorem part_le {L : ℕ}
    (h : ∀ X : Observable, Test r X (.axial 0) → ∀ M : ℝ, 0 < M → (∀ σ, |X σ| ≤ M) →
      prediction β X L ≤ bound B q r L M)
    (hX : Test r X) (i : Fin 3) {M : ℝ} (hM : 0 < M) (hb : ∀ σ, |X σ| ≤ M) :
    prediction β (X - flip i X) L ≤ bound B q r L (2*M) := by
  rw [← rotate_prediction i (part hX i).bounded.1]
  refine h _ (rotate_test i (part hX i)) (2*M) (by positivity) ?_
  intro σ
  change |X (σ ∘ swap i) - X ((σ ∘ swap i) ∘ (Parity.axial i).point)| ≤ _
  rw [two_mul]
  exact (abs_sub ..).trans (add_le_add (hb _) (hb _))

theorem central {L : ℕ}
    (h : ∀ X : Observable, Test r X (.axial 0) → ∀ M : ℝ, 0 < M → (∀ σ, |X σ| ≤ M) →
      prediction β X L ≤ bound B q r L M)
    (hX : Test r X) {M : ℝ} (hM : 0 < M) (hb : ∀ σ, |X σ| ≤ M) :
    prediction β X L ≤ bound (3*B) q r L M := by
  have h0 := flip_test hX 0
  have h1 := flip_test h0 1
  have p₀ := part_le h hX 0 hM hb
  have p₁ := part_le h h0 1 hM (fun σ => hb _)
  have p₂ := part_le h h1 2 hM (fun σ => hb _)
  have b₀ := (part hX 0).bounded
  have b₁ := (part h0 1).bounded
  have b₂ := (part h1 2).bounded
  have he := (prediction_add_le (β := β) (b₀.add b₁) b₂ L).trans (add_le_add
    ((prediction_add_le b₀ b₁ L).trans (add_le_add p₀ p₁)) p₂)
  rw [← telescoping hX,← two_smul ℝ,prediction_smul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  unfold bound at he ⊢
  linarith only [he]

/-- The bounded estimate for all inversion-odd tests at distances beyond
32 radii and below a small part of the correlation length. -/
theorem bounded_of_axial (ht : Current.BoundedTwist) (hq : 0 ≤ q) (hA : 0 < A)
    (hc : Controlled θ A q (.axial 0)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℕ in atTop, ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ s : ℕ, 32*r ≤ s → (s:ℝ) * Thermal.m β ≤ θ → SupBound ν K q r s .full := by
  obtain ⟨B,hB,hw⟩ := wall_power ht hA hq hc
  obtain ⟨C,hC,hbase⟩ := mirror_bound_of_twist ht
  refine ⟨C * (3*B) * (32:ℝ)^q,by positivity,?_⟩
  filter_upwards [hw,eventually_gt_atTop 0] with r hp hr β ν hν s hs hm X hX M hM hb
  have hm₀ : 0 ≤ Thermal.m β := m_nonneg (Length.in_band hν.band)
  have hu := central (β := β) (L := s/16) (B := B) (q := q) (fun Y hY N hN hy =>
    hp β ν hν Y hY N hN hy (s/16) (by omega)
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_self s 16)) hm₀).trans hm))
    hX hM hb
  have hh := hbase β ν hν (s/16) (by omega) X hX.bounded
    (dependsOn_box_mono (by omega : r ≤ s/16) hX.support) s (by omega)
  refine (hh.trans (mul_le_mul_of_nonneg_left hu hC.le)).trans ?_
  have hg : (r:ℝ)/((s/16:ℕ):ℝ) ≤ 32*((r:ℝ)/s) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))]
    have hz : (s:ℝ) ≤ 32 * ((s/16:ℕ):ℝ) :=
      by exact_mod_cast (show s ≤ 32*(s/16) by omega)
    exact (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg r)).trans_eq (by ring)
  have hg' := Real.rpow_le_rpow (by positivity) hg hq
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 32) (by positivity)] at hg'
  unfold bound
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg' (by positivity : 0 ≤ 3*B)) hM.le) hC.le).trans_eq (by ring)

/-- The full odd gain in sixth moment, at every distance below a small
part of the correlation length. -/
theorem gain (ht : Current.BoundedTwist) (hq : 0 ≤ q) (hq' : q < 5/2)
    (hr : Reduces q (.axial 0)) : ∃ A θ : ℝ, 0 < A ∧ 0 < θ ∧ Controlled θ A q .full := by
  obtain ⟨A₀,θ,hA₀,hθ,hc₀⟩ := controlled ht hq hq' hr
  obtain ⟨K,hK,hk⟩ := bounded_of_axial ht hq hA₀ hc₀
  obtain ⟨C,hC,hc⟩ := Odd.price_of_twist ht
  obtain ⟨d,hd⟩ := exists_small hC hq'
  have hp := count_pos d
  obtain ⟨R,hR⟩ := eventually_atTop.mp hk
  obtain ⟨b,hb,hb',hh⟩ := threshold q d 32
  let J := Real.sqrt (2*C) * (b:ℝ)^q
  let A := max (4*K*count d^2) (J+1)
  have hJ : 0 ≤ J := by unfold J; positivity
  have hA : 0 < A := lt_of_lt_of_le (show 0 < J+1 by linarith) (le_max_right _ _)
  refine ⟨A,θ/2,hA,half_pos hθ,?_⟩
  filter_upwards [eventually_ge_atTop R,eventually_gt_atTop 0] with r hRr hr β ν hν s hs hm
  have hm₀ : 0 ≤ Thermal.m β := m_nonneg (Length.in_band hν.band)
  refine Odd.induct_window (S := s) hν hA hq hC (hc β inferInstance) ?_ hd hb' hh
    (le_max_left _ _) ((show J ≤ J+1 by linarith).trans (le_max_right _ _)) hRr hr hs
    (Nat.sub_le _ _)
  intro t l hRt _ _ htl hl _
  refine hR t hRt β ν hν l ((Nat.mul_le_mul_right t hb).trans htl) ?_
  have h₁ : (l:ℝ) ≤ 2*s := by exact_mod_cast hl
  linarith only [mul_le_mul_of_nonneg_right h₁ hm₀,hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report
end
