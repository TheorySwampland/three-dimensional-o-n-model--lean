module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Lower.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe.Separation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe.Spacing

/-! The close pairs occupy a small fraction of the cube and carry little total response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

open Finset
open Panel (Ends)
open scoped BigOperators

open Truncate.Probe (close close_mean)

private def near (δ : ℝ) (d : Ends r) := close δ d.1.val d.2

private theorem near_square (hδ : 0 < δ) (hu : δ ≤ 1) (hr : 1 ≤ δ * r) :
    (𝔼 d : Ends r, near δ d ^ 2) ≤ 27*δ := by
  let _ : Nonempty (Panel.Point r) := ⟨⟨0,mem_box_norm.mpr (by simp)⟩⟩
  have he (d : Ends r) : near δ d ^ 2 = near δ d := by
    unfold near close
    split <;> norm_num
  simp only [he]
  rw [Panel.expect_pair]
  exact (expect_le_expect fun j _ => close_mean hδ hu hr j.val).trans_eq (Fintype.expect_const _)

theorem cost_mean :
    ∃ D > (0:ℝ), ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ r : ℕ, 2 ≤ r →
      (2*r:ℝ) * m β ≤ 1 → (𝔼 d : Ends r, pairCost β r d.1.val d.2.val ^ 2) ≤
        D * (level β r ^ 2)^2 := by
  obtain ⟨D,hD,hd⟩ := cost_square
  refine ⟨D,hD,fun β hβ r hr hm => ?_⟩
  have hc : 0 < ((box r).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨0,mem_box_norm.mpr (by simp)⟩)
  rw [Panel.expect_pair]
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_coe,← sum_div]
  rw [div_le_iff₀ hc,div_le_iff₀ hc]
  exact (hd β hβ r hr hm).trans_eq (by ring)

theorem price_mean (hN : 0 ≤ N) (hμ : Row β μ) (hR : 2*r+1 ≤ R)
    (hb : Strong β 128 (outer μ (dipole a b)) R N)
    (hc : (𝔼 d : Ends r, pairCost β r d.1.val d.2.val ^ 2) ≤ D * (level β r ^ 2)^2) :
    (𝔼 d : Ends r, outer μ (dipole a b) (cosine (dipole d.1.val d.2.val)) ^ 2) ≤
      D * (N * level β r ^ 2)^2 := by
  have hp (d : Ends r) :
      outer μ (dipole a b) (cosine (dipole d.1.val d.2.val)) ^ 2 ≤
        N^2 * pairCost β r d.1.val d.2.val ^ 2 := by
    rw [← sq_abs,← mul_pow]
    have h := high_pair hμ.pos.le hR d.1.property d.2.property
    have hu := hb _ (cosine (dipole d.1.val d.2.val)).continuous
      ((dipole_local d.1.property d.2.property).mono hR |>.part 0)
    exact pow_le_pow_left₀ (abs_nonneg _) (hu.trans (mul_le_mul_of_nonneg_left h hN)) _
  refine (expect_le_expect fun d _ => hp d).trans ?_
  rw [← mul_expect]
  exact (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans_eq (by ring)


theorem away (hδ : 0 < δ) (hu : δ ≤ 1) (hr : 1 ≤ δ * r) (hε : 0 < ε)
    (hN : 0 ≤ N) (hd : 27*δ*D ≤ (ε/2)^2)
    (hc : (𝔼 d : Ends r, outer μ (dipole a b) (cosine (dipole d.1.val d.2.val)) ^ 2) ≤
      D * (N * level β r ^ 2)^2)
    (hh : ¬Panel.Small β μ (dipole a b) r N ε) :
    ∃ d : Ends r, δ*r ≤ ‖d.1.val-d.2.val‖ ∧ ε/2*N * level β r ^ 2 ≤
      outer μ (dipole a b) (cosine (dipole d.1.val d.2.val)) := by
  let _ : Nonempty (Panel.Point r) := ⟨⟨0,mem_box_norm.mpr (by simp)⟩⟩
  let f := fun d : Ends r => outer μ (dipole a b) (cosine (dipole d.1.val d.2.val))
  let A := N * level β r ^ 2
  have hA : 0 ≤ A := by unfold A; positivity
  by_contra! hbad
  have step (d : Ends r) : f d ≤ ε/2*A + near δ d * |f d| := by
    by_cases h : ‖d.2.val-d.1.val‖ < δ*r
    · rw [near,close,ite_eq_left h,one_mul]
      exact (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))
    rw [near,close,ite_eq_right h,zero_mul,add_zero]
    rw [norm_sub_rev] at h
    exact (hbad d (le_of_not_gt h)).le.trans_eq (mul_assoc ..)
  have hsmall : (𝔼 d : Ends r, near δ d * |f d|) ≤ ε/2*A := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine (expect_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    simp only [sq_abs]
    refine (mul_le_mul (near_square hδ hu hr) hc
      (expect_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
    rw [mul_pow (ε/2),← mul_assoc (27*δ)]
    exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
  apply hh
  change (𝔼 d, f d) ≤ _
  refine (expect_le_expect fun d _ => step d).trans ?_
  rw [expect_add_distrib,Fintype.expect_const]
  exact (add_le_add le_rfl hsmall).trans_eq (by unfold A; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
end
