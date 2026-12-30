module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell.Scale
import Mathlib.Tactic.Linarith

/-! Cover an arbitrary part of a cube by smaller cubes. Keep only
centres whose small cube meets the part to be covered. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell

open Filter MeasureTheory Finset StatisticalMechanics
open Equator.Prior.Sheet (Covered Graph cube_mono window)
open Equator.Window.Bridge (in_cube)
open Equator.Window.Ramp (neighbor_ball)
open UniqueCFT.Entropy (cmi cmi_symm cmi_chain Submodular)
open Stress.Fixed.Construction.Displacement.Report

variable {R r n t k l : ℕ} {o c d : Site} {A B J P T U V : Finset Site}

private theorem line {y s R q : ℤ} (hR : 1 ≤ R) (hs : s < q*R) (hy : |y| ≤ s) :
    ∃ z : ℤ, |z| ≤ q ∧ |R*z| ≤ s ∧ |y - R*z| ≤ R := by
  have h (y : ℤ) (h₀ : 0 ≤ y) (hy : y ≤ s) :
      ∃ z : ℤ, |z| ≤ q ∧ |R*z| ≤ s ∧ |y - R*z| ≤ R := by
    have h₁ : R * (y/R) ≤ y := Int.mul_ediv_self_le (by omega)
    have h₂ : y < R * (y/R) + R := Int.lt_mul_ediv_self_add (by omega)
    have h₃ : 0 ≤ y/R := Int.ediv_nonneg h₀ (by omega)
    have h₄ : y/R < q := Int.ediv_lt_of_lt_mul (by omega) (by linarith)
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

@[irreducible] private def candidates (o : Site) (R q : ℕ) : Finset Site :=
  (Fintype.piFinset fun _ : Fin 3 => Icc (-(q:ℤ)) q).image fun z i => o i + R*z i

private theorem candidates_card (o : Site) (R q : ℕ) : (candidates o R q).card ≤ (2*q+1)^3 := by
  unfold candidates
  refine card_image_le.trans ?_
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Int.card_Icc]
  exact Nat.pow_le_pow_left (by omega) _

private theorem candidates_mem (o : Site) (R q : ℕ) {z : Site} (h : ∀ i, |z i| ≤ q) :
    (fun i => o i + R*z i) ∈ candidates o R q := by
  unfold candidates
  exact mem_image_of_mem _ (Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (abs_le.mp (h i)))

private theorem cube_grid {s R q : ℕ} (hR : 1 ≤ R) (hs : s < q*R) (o : Site) :
    ∃ I : Finset Site, I.card ≤ (2*q+1)^3 ∧ I ⊆ move o (box s) ∧
      move o (box s) ⊆ I.biUnion fun c => move c (box R) := by
  classical
  refine ⟨(candidates o R q).filter (· ∈ move o (box s)),?_,fun x h => (mem_filter.mp h).2,?_⟩
  · exact (card_filter_le _ _).trans (candidates_card o R q)
  intro x hx
  have hd := in_cube.mp hx
  have hy (i : Fin 3) : |x i - o i| ≤ (s:ℤ) := by
    have h := (dist_le_pi_dist x o i).trans hd
    rw [Int.dist_eq] at h
    exact_mod_cast h
  have hR' : (1:ℤ) ≤ R := by exact_mod_cast hR
  have hs' : (s:ℤ) < (q:ℤ)*R := by exact_mod_cast hs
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
  have hm : c ∈ candidates o R q := by
    rw [he]
    exact candidates_mem o R q h₁
  have hI : c ∈ (candidates o R q).filter (· ∈ move o (box s)) := mem_filter.mpr ⟨hm,hc⟩
  rw [mem_biUnion]
  refine ⟨c,hI,?_⟩
  rw [in_cube,dist_pi_le_iff (Nat.cast_nonneg _)]
  intro i
  rw [Int.dist_eq]
  have h : |x i - c i| ≤ (R:ℤ) := by
    rw [show x i - c i = x i - o i - R*z i by rw [he]; ring]
    exact h₃ i
  exact_mod_cast h

def piece (A : Finset Site) (r : ℕ) (c : Site) := A ∩ move c (box r)

variable {β : ℝ} {q : ℕ}

theorem cover (h : Scale β R n r q) (ha : A ⊆ move o (box (3*R))) :
    ∃ I : Finset Site, (I.card:ℝ) ≤ (2000 * (1+n*Thermal.m β))^3 ∧
      I ⊆ move o (box (3*R)) ∧ (∀ c ∈ I, (piece A r c).Nonempty) ∧
      A = I.biUnion (piece A r) := by
  classical
  obtain ⟨E,hE,he,hf⟩ := cube_grid h.start h.grid o
  refine ⟨E.filter (fun c => (piece A r c).Nonempty),?_,(filter_subset _ _).trans he,
    fun i hi => (mem_filter.mp hi).2,?_⟩
  · refine (Nat.cast_le.mpr ((card_filter_le _ _).trans hE)).trans ?_
    push_cast
    exact pow_le_pow_left₀ (by positivity) h.count _
  ext x
  constructor
  · intro hx
    obtain ⟨c,hc,hxc⟩ := mem_biUnion.mp (hf (ha hx))
    have hy : x ∈ piece A r c := mem_inter.mpr ⟨hx,hxc⟩
    exact mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨hc,⟨x,hy⟩⟩,hy⟩
  intro hx
  obtain ⟨c,_,hc⟩ := mem_biUnion.mp hx
  exact (mem_inter.mp hc).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell
end
