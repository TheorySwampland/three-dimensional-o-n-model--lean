module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Shell
public import UniqueCFT.Entropy.Contact.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Pass.Distance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The two sampled windows are separated from the enclosing
lattice shells at all sufficiently small relative shell widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Finset StatisticalMechanics PhaseDiagram.Pressure
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Recovery.Block
open Recovery.Block.Screen (region Separates)
open Recovery.Relay.Screen (Rectangular)
open Plane (place)

variable {N δ : ℝ} {ω : Circle × ℂ} {k : ℕ}

theorem sample_shell_separated {A B : Set ℂ} (hA : Window A) (hB : Window B)
    (hd : ∀ a ∈ A, ∀ b ∈ B, δ ≤ ‖a-b‖) (hN : 0 < N) (hk : 2*(k:ℝ) < N*δ) :
    Disjoint (region ((sites ω (magnify N A)).image place) k) ((sites ω (magnify N B)).image place) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨_,hc,hnear⟩ := mem_biUnion.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx'
  obtain ⟨a,ha,ha'⟩ := (mem_sites (hA.magnify hN).bounded).mp hi
  obtain ⟨b,hb,hb'⟩ := (mem_sites (hB.magnify hN).bounded).mp hj
  have hgap : N*δ ≤ ‖position ω i - position ω j‖ := by
    rw [← ha',← hb',← smul_sub,norm_smul,Real.norm_of_nonneg hN.le]
    exact mul_le_mul_of_nonneg_left (hd a ha b hb) hN.le
  obtain ⟨p,hp⟩ := Rim.Pass.lower hgap
  have hb (a : Fin 2) : |(i a : ℝ)-j a| ≤ k := by
    rw [abs_le]
    fin_cases a
    · have h := Cover.mem_cube.mp hnear 1
      change i 0 - (k:ℤ) ≤ j 0 ∧ j 0 ≤ i 0 + (k:ℤ) at h
      have h₁ : (i 0 : ℝ) - k ≤ j 0 := by exact_mod_cast h.1
      have h₂ : (j 0 : ℝ) ≤ i 0 + k := by exact_mod_cast h.2
      change -(k:ℝ) ≤ (i 0 : ℝ) - j 0 ∧ (i 0 : ℝ) - j 0 ≤ k
      exact ⟨by linarith only [h₁,h₂],by linarith only [h₁,h₂]⟩
    · have h := Cover.mem_cube.mp hnear 2
      change i 1 - (k:ℤ) ≤ j 1 ∧ j 1 ≤ i 1 + (k:ℤ) at h
      have h₁ : (i 1 : ℝ) - k ≤ j 1 := by exact_mod_cast h.1
      have h₂ : (j 1 : ℝ) ≤ i 1 + k := by exact_mod_cast h.2
      change -(k:ℝ) ≤ (i 1 : ℝ) - j 1 ∧ (i 1 : ℝ) - j 1 ≤ k
      exact ⟨by linarith only [h₁,h₂],by linarith only [h₁,h₂]⟩
  linarith only [hb p,hp,hk]

theorem sample_shell_extent {A : Set ℂ} (hA : Window A) :
    ∃ R : ℝ, ∀ (ω : Circle × ℂ), ω.2 ∈ cell → ∀ (N : ℝ), 0 < N → ∀ m : ℕ,
      N*R+2 ≤ m → (sites ω (magnify N A)).image place ⊆ move 0 (box m) := by
  obtain ⟨R,hR⟩ := hA.bounded.exists_norm_le
  refine ⟨R,fun ω hω N hN m hm x hx => ?_⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨z,hz,he⟩ := (mem_sites (hA.magnify hN).bounded).mp hj
  have hn : ‖position ω j‖ ≤ N*R := by
    rw [← he,norm_smul,Real.norm_of_nonneg hN.le]
    exact mul_le_mul_of_nonneg_left (hR z hz) hN.le
  have h : ‖embed j‖ ≤ m := by
    have hs := norm_sub_le (embed j + ω.2) ω.2
    rw [add_sub_cancel_right] at hs
    rw [position,LinearIsometryEquiv.norm_map] at hn
    exact hs.trans ((add_le_add hn (norm_le_two_of_mem_cell hω)).trans hm)
  have hi (a : Fin 2) : |(j a : ℝ)| ≤ m := (Prior.Square.coordinate_le j a).trans h
  apply Cover.mem_cube.mpr
  intro i
  simp only [Pi.zero_apply,zero_sub,zero_add]
  fin_cases i
  · change -(m:ℤ) ≤ 0 ∧ 0 ≤ (m:ℤ)
    constructor <;> omega
  · change -(m:ℤ) ≤ j 0 ∧ j 0 ≤ m
    exact_mod_cast (abs_le.mp (hi 0))
  · change -(m:ℤ) ≤ j 1 ∧ j 1 ≤ m
    exact_mod_cast (abs_le.mp (hi 1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
