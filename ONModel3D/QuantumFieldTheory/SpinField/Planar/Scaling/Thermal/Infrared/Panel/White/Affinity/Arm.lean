module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Arm.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Arm.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Arm.Translate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common exponent works on all translated annuli in the entire band.
The threshold in the moment estimate is absorbed by dilating the inner radius once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Arm

open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory

open Band.Bridge (box_mono)

/-- Restrict both single-ended tests to the same shell. For the test with
a puncture, first exchange the inner and outer ends of each crossing. -/
theorem two_ends (β : Length.Band) {r L t : ℕ} {Λ : Finset Site} {b : ℝ}
    (hr : 1 ≤ r) (hrt : r ≤ t) (hL : 64 * (64 * t) ≤ L) (hd : box L ⊆ Λ)
    (h : loss β Λ (window t L) (cubeWall (64 * t)) (cubeWall L) ≤ b) :
    loss β Λ (box L) (box r) (cubeWall L) ≤ b ∧
    loss β Λ (Λ \ box (r - 1)) (Λ \ box (L - 1)) (cubeWall r) ≤ b := by
  have hw : box L \ box (64 * t - 1) ⊆ window t L := by
    intro x hx
    obtain ⟨h', hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨h', fun he =>
      hn (box_mono (by omega : 4 * t ≤ 64 * t - 1) he)⟩
  have hw' : window t L ⊆ Λ \ box (r - 1) := by
    intro x hx
    obtain ⟨h', hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hd h', fun he =>
      hn (box_mono (by omega : r - 1 ≤ 4 * t) he)⟩
  have hsmall : box r ⊆ box (64 * t - 1) := box_mono (by omega)
  constructor
  · exact (loss_restrict β Λ Finset.sdiff_subset (by omega) (by omega) hw hsmall
      (fun _ hy => (Finset.mem_sdiff.mp hy).2)).trans h
  · rw [loss_swap β]
    exact (loss_restrict β Λ hw' (by omega) (by omega) hw
      (Finset.sdiff_subset.trans hsmall) (fun _ hy => (Finset.mem_sdiff.mp hy).2)).trans h

theorem centered_bound (ht : Current.BoundedTwist) :
    ∃ a C : ℝ, 2 < a ∧ 1 ≤ C ∧ ∀ (β : Length.Band) (Λ : Finset Site) (r L : ℕ),
      1 ≤ r → r ≤ L → box L ⊆ Λ →
        loss β Λ (box L) (box r) (cubeWall L) ≤ C * ((r : ℝ) / L) ^ a ∧
        loss β Λ (Λ \ box (r - 1)) (Λ \ box (L - 1)) (cubeWall r) ≤
          C * ((r : ℝ) / L) ^ a := by
  obtain ⟨a,C,K,N,ha,hC,hrate⟩ := annular_rate ht
  let d := N + 1
  let H := max 4096 K
  let F := max 1 (max C (H ^ a))
  have ha' : 0 ≤ a := by linarith
  have hd : 1 ≤ d := Nat.succ_pos _
  have hH : 4096 ≤ H := le_max_left _ _
  have hF : 1 ≤ F := le_max_left _ _
  refine ⟨a, F * (d : ℝ) ^ a, ha,
    one_le_mul_of_one_le_of_one_le hF (Real.one_le_rpow (by exact_mod_cast hd) ha'), ?_⟩
  intro β Λ r L hr hrL hΛ
  let t := d * r
  have hrt : r ≤ t := Nat.le_mul_of_pos_left _ hd
  have hNt : N ≤ t := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right d hr)
  have he : F * (d : ℝ) ^ a * ((r : ℝ) / L) ^ a = F * ((t : ℝ) / L) ^ a := by
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), ← mul_div_assoc]
    simp only [t, Nat.cast_mul]
  rw [he]
  by_cases hfar : H * t ≤ L
  · have hl : 64 * (64 * t) ≤ L := by
      have hm : (4096 : ℝ) * t ≤ L :=
        (mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg t)).trans hfar
      exact_mod_cast (show 64 * (64 * (t : ℝ)) ≤ L by linarith)
    have hk : K * t ≤ L :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg t)).trans hfar
    apply two_ends β hr hrt hl hΛ
    exact (hrate β t L hNt hl hk Λ (Finset.sdiff_subset.trans hΛ)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
  · have hshort : 1 ≤ F * ((t : ℝ) / L) ^ a := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (show H ^ a ≤ F from (le_max_right _ _).trans (le_max_right _ _))
        (by positivity : 0 ≤ ((t : ℝ) / L) ^ a))
      rw [← Real.mul_rpow (by linarith : 0 ≤ H) (by positivity), ← mul_div_assoc]
      apply Real.one_le_rpow _ ha'
      rw [le_div_iff₀ (by exact_mod_cast hr.trans hrL : 0 < (L : ℝ)), one_mul]
      exact (not_le.mp hfar).le
    exact ⟨(loss_le_one β _ _ _ _).trans hshort, (loss_le_one β _ _ _ _).trans hshort⟩

/-- Both orientations of the single-ended test have a strictly better
than quadratic power, with one constant for all volumes and centers. -/
theorem bound (ht : Current.BoundedTwist) :
    ∃ a C : ℝ, 2 < a ∧ 1 ≤ C ∧ ∀ (β : Length.Band) (x : Site) (Λ : Finset Site) (r L : ℕ),
      1 ≤ r → r ≤ L → move x (box L) ⊆ Λ →
        loss β Λ (move x (box L)) (move x (box r)) (move x (cubeWall L)) ≤
          C * ((r : ℝ) / L) ^ a ∧
        loss β Λ (Λ \ move x (box (r - 1))) (Λ \ move x (box (L - 1)))
          (move x (cubeWall r)) ≤ C * ((r : ℝ) / L) ^ a := by
  obtain ⟨a, C, ha, hC, h⟩ := centered_bound ht
  refine ⟨a, C, ha, hC, ?_⟩
  intro β x Λ r L hr hrL hΛ
  let Ω := move (-x) Λ
  have he : move x Ω = Λ := by
    ext y
    simpa only [Ω, add_neg_cancel_left] using
      (mem_move (Λ := Ω) x (-x + y)).trans (mem_move (Λ := Λ) (-x) y)
  have hΩ : box L ⊆ Ω := by
    intro y hy
    exact (mem_move x y).mp (show x + y ∈ move x Ω by
      rw [he]
      exact hΛ ((mem_move x y).mpr hy))
  obtain ⟨h₁, h₂⟩ := h β Ω r L hr hrL hΩ
  have hs (B : Finset Site) : move x (Ω \ B) = move x Ω \ move x B :=
    Finset.map_sdiff _ _
  rw [← he, ← hs, ← hs, loss_move β, loss_move β]
  exact ⟨h₁, h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Arm
end
