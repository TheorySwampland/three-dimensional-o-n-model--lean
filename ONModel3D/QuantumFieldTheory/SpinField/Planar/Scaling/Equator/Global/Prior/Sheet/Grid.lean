module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Geometry
import Mathlib.Tactic.Linarith

/-! Cover a cube by a bounded number of smaller cubes with centers in
the same cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open Finset StatisticalMechanics
open Window.Bridge (in_cube)

private theorem line {y s R : ℤ} (hR : 1 ≤ R) (hs : s < 7*R) (hy : |y| ≤ s) :
    ∃ z : ℤ, |z| ≤ 6 ∧ |R*z| ≤ s ∧ |y - R*z| ≤ R := by
  have h (y : ℤ) (h₀ : 0 ≤ y) (hy : y ≤ s) :
      ∃ z : ℤ, |z| ≤ 6 ∧ |R*z| ≤ s ∧ |y - R*z| ≤ R := by
    have h₁ : R * (y/R) ≤ y := Int.mul_ediv_self_le (by omega)
    have h₂ : y < R * (y/R) + R := Int.lt_mul_ediv_self_add (by omega)
    have h₃ : 0 ≤ y/R := Int.ediv_nonneg h₀ (by omega)
    have h₄ : y/R < 7 := Int.ediv_lt_of_lt_mul (by omega) (by linarith)
    have h₅ : 0 ≤ R * (y/R) := mul_nonneg (by omega) h₃
    exact ⟨y/R,abs_le.mpr ⟨by omega,by omega⟩,abs_le.mpr ⟨by omega,by omega⟩,
      abs_le.mpr ⟨by omega,by omega⟩⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  rcases le_total 0 y with h₀|h₀
  · exact h y h₀ h₂
  obtain ⟨z,hz,hz',hd⟩ := h (-y) (by omega) (by omega)
  refine ⟨-z,by rwa [abs_neg],by rwa [mul_neg,abs_neg],?_⟩
  rw [← abs_neg]
  convert hd using 2
  ring

@[irreducible] private noncomputable def candidates (o : Site) (R : ℕ) : Finset Site :=
  (Fintype.piFinset fun _ : Fin 3 => Icc (-6:ℤ) 6).image fun z i => o i + R*z i

private theorem candidates_card (o : Site) (R : ℕ) : (candidates o R).card ≤ 2197 := by
  unfold candidates
  refine card_image_le.trans ?_
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Int.card_Icc]
  norm_num

private theorem candidates_mem (o : Site) (R : ℕ) {z : Site} (h : ∀ i, |z i| ≤ 6) :
    (fun i => o i + R*z i) ∈ candidates o R := by
  unfold candidates
  exact mem_image_of_mem _ (Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (abs_le.mp (h i)))

theorem cube_grid {s R : ℕ} (hR : 1 ≤ R) (hs : s < 7*R) (o : Site) :
    ∃ I : Finset Site, I.card ≤ 2197 ∧ I ⊆ move o (box s) ∧
      move o (box s) ⊆ I.biUnion fun c => move c (box R) := by
  classical
  refine ⟨(candidates o R).filter (· ∈ move o (box s)),?_,fun x h => (mem_filter.mp h).2,?_⟩
  · exact (card_filter_le _ _).trans (candidates_card o R)
  intro x hx
  have hd := in_cube.mp hx
  have hy (i : Fin 3) : |x i - o i| ≤ (s:ℤ) := by
    have h := (dist_le_pi_dist x o i).trans hd
    rw [Int.dist_eq] at h
    exact_mod_cast h
  have hR' : (1:ℤ) ≤ R := by exact_mod_cast hR
  have hs' : (s:ℤ) < 7*R := by exact_mod_cast hs
  choose z h₁ h₂ h₃ using fun i => line hR' hs' (hy i)
  obtain ⟨c,he⟩ : ∃ c : Site, c = fun i => o i + R*z i := ⟨_,rfl⟩
  have hc : c ∈ move o (box s) := by
    rw [in_cube,dist_pi_le_iff (Nat.cast_nonneg _)]
    intro i
    rw [Int.dist_eq]
    have h : |c i - o i| ≤ (s:ℤ) := by
      rw [show c i - o i = R*z i by rw [he]; ring]
      exact h₂ i
    exact_mod_cast h
  have hm : c ∈ candidates o R := by
    rw [he]
    exact candidates_mem o R h₁
  have hI : c ∈ (candidates o R).filter (· ∈ move o (box s)) := mem_filter.mpr ⟨hm,hc⟩
  rw [mem_biUnion]
  refine ⟨c,hI,?_⟩
  rw [in_cube,dist_pi_le_iff (Nat.cast_nonneg _)]
  intro i
  rw [Int.dist_eq]
  have h : |x i - c i| ≤ (R:ℤ) := by
    rw [show x i - c i = x i - o i - R*z i by rw [he]; ring]
    exact h₃ i
  exact_mod_cast h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
