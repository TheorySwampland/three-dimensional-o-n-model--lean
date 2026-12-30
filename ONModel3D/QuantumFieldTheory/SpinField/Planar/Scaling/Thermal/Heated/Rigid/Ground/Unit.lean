module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.Envelope

/-! The higher moment of a centered thermal bond has the same
price as its first prediction, including the range where the
unit is frozen at the heating scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open NonGaussian (betaChi)
open Detect (Row gibbsAverage freeCube prediction)
open Truncate (Strong high high_pow high_nonneg)
open Heated.Insertion (Base centered centered_bound centered_depends centered_continuous)
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {β C A : ℝ} {X : Observable} {r R k : ℕ}

open Heated.Insertion.Difference (frozen frozen_pos frozen_ratio bond_frozen)

private theorem step {E M N D B Q P F x y z : ℝ}
    (hE : 0 < E) (hM : 0 < M) (hN : 0 < N) (hD : 0 < D)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (he : 2 * E * D * B ≤ 1) (hb : 2 * E * M * N * B ≤ Q)
    (hf : F ≤ B * P) (hx : x ≤ N * F) (hy : y ≤ Q * F)
    (hz : z ≤ E * (M * x + D * y)) : z ≤ Q * P := by
  have h₁ := mul_le_mul_of_nonneg_right hb hP
  have h₂ := mul_le_mul_of_nonneg_right he (mul_nonneg hQ hP)
  refine hz.trans ?_
  have ha := hx.trans (mul_le_mul_of_nonneg_left hf hN.le)
  have hc := hy.trans (mul_le_mul_of_nonneg_left hf hQ)
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ha hM.le) (mul_le_mul_of_nonneg_left hc hD.le)) hE.le).trans ?_
  linarith only [h₁,h₂]

theorem high_bond (b : Base ν S hS p) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ n : ℕ, 0 < n → ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ μ,
      Row (temperature betaChi (Unit.T ν) n t) μ → ∀ j : Fin 3, ∀ R : ℕ, 1 ≤ R →
      high (temperature betaChi (Unit.T ν) n t) 128 (centered μ j) R ≤ Q * frozen ν n R := by
  obtain ⟨_,_,hH,hf⟩ := b.flow
  obtain ⟨N,hN,hg⟩ := bond_frozen b.free b.nonzero b.recovers hH hf zero_le_one
  obtain ⟨a,B,ha,ha',hB,hu⟩ := Heated.Insertion.unit_ratio b.free b.nonzero b.recovers
  obtain ⟨b₀,E,hE,h₀⟩ := high_nested
  have hB' := zero_lt_one.trans_le hB
  let η := (2*E*(B*4^a))⁻¹
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨b₁,K,M,hb,hK,hM,hs⟩ := Truncate.estimate hη
  let m := max b₀ b₁
  let L := 2*K*m
  have hK' : (1:ℝ) ≤ K := Nat.one_le_cast.mpr (by omega)
  have hK₀ : (0:ℝ) < K := zero_lt_one.trans_le hK'
  let H := B * (4*(K:ℝ))^a
  have hH' : 0 < H := by unfold H; positivity
  let Q := max (2*E*M*N*H) (2 / Unit.p ν L)
  have hQ : 0 < Q := lt_max_of_lt_left (by positivity)
  have he : 2 * E * (η * (K:ℝ)^(-(95/32:ℝ))) * H ≤ 1 := by
    have hx := Real.rpow_le_one_of_one_le_of_nonpos hK' (show a-95/32 ≤ 0 by
      linarith only [ha'])
    refine le_trans (le_of_eq ?_) hx
    unfold H η
    rw [Real.mul_rpow (by norm_num) hK₀.le,sub_eq_add_neg,Real.rpow_add hK₀]
    field_simp
  refine ⟨Q,hQ,fun n hn t ht μ hμ j => ?_⟩
  let β := temperature betaChi (Unit.T ν) n t
  have hc := centered_continuous μ j
  have hd (r : ℕ) (hr : 1 ≤ r) := dependsOn_box_mono hr (centered_depends μ j)
  intro R
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    intro hR
    by_cases h : R < L
    · have hp := Unit.p_pos b.free L
      have h₁ : 2 ≤ Q * Unit.p ν L := (div_le_iff₀ hp).mp (le_max_right ..)
      exact (high_plain β R (by decide : 0 < 128) zero_le_two (centered_bound μ j)).trans
        (h₁.trans (mul_le_mul_of_nonneg_left (Unit.p_antitone b.free
          ((min_le_left R n).trans h.le)) hQ.le))
    let s := R / (2*K)
    have hK₂ : 0 < 2*K := by omega
    have hm : m ≤ s := (Nat.le_div_iff_mul_le hK₂).mpr (by rw [mul_comm]; exact le_of_not_gt h)
    have h₁ : b₁ ≤ s := (le_max_right ..).trans hm
    have h₂ : b₀ ≤ s := (le_max_left ..).trans hm
    have hr : 2*(K*s) ≤ R := by rw [← mul_assoc,mul_comm (2*K)]; exact Nat.div_mul_le_self _ _
    have hks : s ≤ K*s := Nat.le_mul_of_pos_left _ (by omega)
    have hs' : s < R := by omega
    have hs₀ : 1 ≤ s := by omega
    have hratio : (R:ℝ)/s ≤ 4*(K:ℝ) := by
      have hv := Nat.div_add_mod R (2*K)
      change 2*K*s + R%(2*K) = R at hv
      have hu' : R%(2*K) < 2*K := Nat.mod_lt _ hK₂
      have hn' := Nat.le_mul_of_pos_right (2*K) hs₀
      have hk : 2*K*s + 2*K*s = 4*K*s := by ring
      rw [div_le_iff₀ (Nat.cast_pos.mpr hs₀)]
      exact_mod_cast (by omega : R ≤ 4*K*s)
    have hcost : frozen ν n s ≤ H * frozen ν n R := by
      have ha₀ : 0 ≤ a := by linarith only [ha]
      exact (frozen_ratio b.free ha₀ hB hu hn hs₀ hs'.le).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hratio ha₀) hB'.le) (frozen_pos b.free ..).le)
    have ht₁ := hs β μ hμ s h₁ _ hc (hd s hs₀)
    have ht₂ := h₀ β μ hμ (K*s) R (h₂.trans hks) hr 128 (by decide) _ hc
      (hd (K*s) (hs₀.trans hks))
    exact step hE hM hN (by positivity) (frozen_pos b.free ..).le hQ.le he
      (le_max_left ..) hcost (hg n hn t ht μ hμ j s hs₀) (ih s hs' hs₀)
      (ht₂.trans (mul_le_mul_of_nonneg_left ht₁ hE.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground
end
