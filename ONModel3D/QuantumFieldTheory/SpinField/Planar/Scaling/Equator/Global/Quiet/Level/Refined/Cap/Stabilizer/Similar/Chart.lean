module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Move
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A positive similarity centered at the original disk transports every concentric cut, including the open annular difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar

open Set Metric
open Cap.Window (ring)
open Swap (Narrow)
open Refined.Cell (tile index Resolves algebra anchor anchor_mem envelope sheets wide)
open Refined.Congruence (Twins Tracks Pairs)
open UniqueCFT.Geometry.Wedge (Motion conjugate)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : Set ℂ → VonNeumannAlgebra H} {Ω x : H} {U : Motion H}
    {V A B : Set ℂ} {c d : ℂ} {b i o a a' α m u : ℝ} {k : ℕ}
    {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
    {D : ι → Set ℂ} {D' : ι' → Set ℂ}

local notation "T" => ring c i o
local notation "T'" => ring 0 (α*i) (α*o)

def place (α : ℝ) (c z : ℂ) := α • (z-c)

def chart (hα : 0 < α) (c : ℂ) : ℂ ≃ₜ ℂ :=
  (Homeomorph.subRight c).trans (Homeomorph.smulOfNeZero α hα.ne')

theorem remove (hα : 0 < α) (c : ℂ) (A B : Set ℂ) :
    place α c '' (A \ closure B) = place α c '' A \ closure (place α c '' B) := by
  have hi : Function.Injective (place α c) := (chart hα c).injective
  have he : place α c '' closure B = closure (place α c '' B) := (chart hα c).image_closure B
  rw [image_sdiff hi,he]

theorem disk (hα : 0 < α) (c : ℂ) (b : ℝ) : place α c '' ball c b = ball 0 (α*b) := by
  have hs : Function.Surjective (place α c) := (chart hα c).surjective
  have hi : Function.Injective (place α c) := (chart hα c).injective
  ext z
  obtain ⟨w,rfl⟩ := hs z
  have hw : place α c w ∈ place α c '' ball c b ↔ w ∈ ball c b := by
    constructor
    · rintro ⟨y,hy,he⟩
      exact hi he ▸ hy
    exact mem_image_of_mem _
  rw [hw,mem_ball,mem_ball_zero_iff,place,norm_smul,
    Real.norm_of_nonneg hα.le,dist_eq_norm,mul_lt_mul_iff_right₀ hα]

theorem belt (hα : 0 < α) (c : ℂ) (i o : ℝ) :
    place α c '' ring c i o = ring 0 (α*i) (α*o) := by
  rw [ring,ring,remove hα,disk hα,disk hα]

theorem narrow (hα : 0 < α) (hu : α*b < 2) (hn : Narrow b i o) :
    Narrow (α*b) (α*i) (α*o) := by
  refine ⟨mul_pos hα hn.positive,hu,mul_lt_mul_of_pos_left hn.lower hα,
    mul_lt_mul_of_pos_left hn.upper hα,?_,?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_left hn.left hα]
  · linarith only [mul_lt_mul_of_pos_left hn.right hα]
  rw [mul_mul_mul_comm,hn.product,mul_pow,sq α]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar
end
