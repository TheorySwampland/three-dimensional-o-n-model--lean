module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height.Affine
import Mathlib.Tactic.Linarith

/-! A common height change in each middle band realizes the
finite shell experiment at either one or two block widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open Letter.Window (Near)
open scoped ENNReal

open Mesh.Height.Minimum (cube mem_cube measurable_cube volume_cube)
open Block.Band (main mid unit start stop margin)
open Block (center width)
open Classical

variable {I : Type} [Fintype I]
    {n L : ℕ} {c v : Site} {C : Near × I → Finset Site} {tag : Near × I → Bool}
    {m δ : ℝ}

def base (ι : Type) (δ : ℝ) : Set (ι → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc (-δ) 1

theorem Test.motion (h : Test n c L v C tag) (b : Bool) {M : ℝ}
    (hm : 0 ≤ m) (hd : δ ∈ Set.Ioc (0:ℝ) 1)
    (hM : 3 ≤ M) (hl : 1 / M ≤ δ) {a : Near × I → ℝ}
    (ha : a ∈ base (Near × I) δ) :
    Ramp.Shell.Motion M m (center c L v) (unit b * width L) (@start n) (@stop n)
      (targets C tag b) (speed c L v C tag m δ) (family c L v C tag m δ a b) := by
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_, fun u _ k t _ x hx => h.affine hx m δ a u k t⟩
  · intro u hu x hx
    obtain ⟨i,_,hi⟩ := mem_targets.mp hx
    rw [family,h.weight hi]
    have h₁ := h.amount_mem i hu
    have h₂ : a i ∈ Set.Icc (-δ) 1 := ha i (Set.mem_univ _)
    have hp := mul_nonneg hd.1.le h₁.1
    have hs := (mul_le_of_le_one_right hd.1.le h₁.2).trans hd.2
    exact ⟨mul_nonneg hm (by linarith [hd.2,h₂.1]),
      (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (by linarith [h₂.2]) hm)⟩
  · intro x _ k
    exact ite_nonneg (mul_nonneg hm hd.1.le) le_rfl
  · intro x hx k hk
    obtain ⟨i,hi,hx⟩ := mem_targets.mp hx
    rw [h.speed_eq hx]
    exact ite_eq_right fun hh => hk (hi ▸ h.inside hh hx)
  · intro k x hx
    obtain ⟨i,hi,hb,hk⟩ := h.middle hx
    refine ⟨mem_targets.mpr ⟨i,hb,hi⟩,?_⟩
    rw [h.speed_eq hi,ite_eq_left hk,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hl hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height
end
