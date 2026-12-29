module

public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith

/-! A bounded holomorphic function with many distinct zeros is small close to their common center. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Borchers

open Metric Set

private theorem factor_zeros {I : Type*} {D : Set ℂ} (hD : IsOpen D)
    (s : I → ℂ) (hi : Function.Injective s) (S : Finset I)
    (hs : ∀ i ∈ S, s i ∈ D) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D)
    (hz : ∀ i ∈ S, f (s i) = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧
      ∀ z, f z = (∏ i ∈ S, (z - s i)) * g z := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨f,hf,by simp⟩
  | @insert a S hnot ih =>
    have ha := Finset.mem_insert_self a S
    let q := dslope f (s a)
    have hq : DifferentiableOn ℂ q D :=
      (Complex.differentiableOn_dslope (hD.mem_nhds (hs a ha))).mpr hf
    have hfac (z : ℂ) : f z = (z - s a) * q z := by
      simpa only [q,smul_eq_mul] using (sub_smul_dslope_of_zero (hz a ha) z).symm
    have hkeep (i : I) (hmem : i ∈ S) : q (s i) = 0 := by
      have hne : i ≠ a := fun h => hnot (h ▸ hmem)
      have he := hfac (s i)
      rw [hz i (Finset.mem_insert_of_mem hmem)] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr (hi.ne hne))
    obtain ⟨g,hg,hg'⟩ := ih (fun i hmem => hs i (Finset.mem_insert_of_mem hmem)) hq hkeep
    refine ⟨g,hg,fun z => ?_⟩
    rw [hfac,hg',Finset.prod_insert hnot,mul_assoc]

theorem many_zero {δ : ℝ} (hδ : 0 < δ) {n : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 δ)) (hb : ∀ z ∈ ball 0 δ, ‖f z‖ ≤ 1)
    (s : Fin n → ℂ) (hi : Function.Injective s) (hs : ∀ i, ‖s i‖ ≤ δ/8)
    (hz : ∀ i, f (s i) = 0) {z : ℂ} (hZ : ‖z‖ ≤ δ/16) :
    ‖f z‖ ≤ (1/2 : ℝ)^n := by
  obtain ⟨g,hg,hfac⟩ := factor_zeros isOpen_ball s hi Finset.univ
    (fun i _ => mem_ball.mpr (by rw [dist_zero_right]; linarith only [hδ,hs i])) hf (fun i _ => hz i)
  let a := 3*δ/8
  have ha : 0 < a := by dsimp [a]; positivity
  have hsub : closedBall (0 : ℂ) (δ/2) ⊆ ball 0 δ :=
    closedBall_subset_ball (by linarith only [hδ])
  have hB (w : ℂ) (hw : w ∈ frontier (ball (0 : ℂ) (δ/2))) : ‖g w‖ ≤ 1/a^n := by
    have hw' := mem_sphere.mp (frontier_ball_subset_sphere hw)
    rw [dist_zero_right] at hw'
    have hlow (i : Fin n) : a ≤ ‖w - s i‖ := by
      have h := norm_add_le (w - s i) (s i)
      rw [sub_add_cancel] at h
      dsimp only [a]
      linarith only [h,hw',hs i]
    have hp : a^n ≤ ∏ i : Fin n, ‖w - s i‖ := by
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => ha.le) (fun i _ => hlow i))
    have hfw := hb w (mem_ball.mpr (by rw [dist_zero_right]; linarith only [hδ,hw']))
    rw [hfac w,norm_mul,Complex.norm_prod] at hfw
    apply (le_div_iff₀ (pow_pos ha _)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans hfw
  have hgz : ‖g z‖ ≤ 1/a^n :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hg.diffContOnCl_ball hsub) hB
      (subset_closure (mem_ball.mpr (by rw [dist_zero_right]; linarith only [hδ,hZ])))
  have hu (i : Fin n) : ‖z - s i‖ ≤ (1/2)*a := by
    have h := norm_sub_le z (s i)
    dsimp only [a]
    linarith only [h,hZ,hs i]
  have hp : (∏ i : Fin n, ‖z - s i‖) ≤ ((1/2)*a)^n := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _) (fun i _ => hu i))
  rw [hfac z,norm_mul,Complex.norm_prod]
  calc
    _ ≤ ((1/2)*a)^n * (1/a^n) :=
      mul_le_mul hp hgz (norm_nonneg _) (pow_nonneg (mul_nonneg (by positivity) ha.le) _)
    _ = (1/2 : ℝ)^n := by
      rw [mul_pow,mul_assoc,mul_one_div_cancel (pow_ne_zero _ ha.ne'),mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Borchers
end
