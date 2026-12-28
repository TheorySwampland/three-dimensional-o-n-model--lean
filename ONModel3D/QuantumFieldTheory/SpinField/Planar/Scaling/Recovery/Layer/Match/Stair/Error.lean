module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Power
import Mathlib.Tactic.Ring

/-! The actual staircase error tends to zero in every free
reference graph at once. All microscopic lengths are allowed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair

open MeasureTheory StatisticalMechanics Critical Filter
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Band.Tree (combine)
open Letter.Bump (unit unit_nonneg)
open NonGaussian (betaChi)
local notation "Ω" => SpinConfiguration 2

variable {ν : State} {S ξ : ℝ}

theorem difference (h : IsFreeBoundaryState betaChi ν) (o i : Site) (l m : ℕ)
    (z : ℝ) (f : RealTest) (j : Fin 2) (σ : Ω) :
    Draw.target o l m (flat ν l) z (stencil m f) j i σ -
      multiplier ν m l z * field ν o (combine m l) f j i σ =
    multiplier ν m l z * magnetic (box (combine m l))
      (fun x => stair ν l m f x - window ν (combine m l) f x) j
      (shift (center o (combine m l) i) σ) := by
  rw [flatten h,field,← mul_sub,magnetic_apply,magnetic_apply,magnetic_apply,
    ← Finset.sum_sub_distrib]
  simp only [sub_mul]

theorem error (h : IsFreeBoundaryState betaChi ν) (f : RealTest)
    (hs : 0 < S) (he : 0 < ξ) :
    ∀ᶠ m : ℕ in atTop, ∀ {π : State} {o i : Site} {l : ℕ} {z : ℝ},
      FreeExterior π (move (center o (combine m l) i) (box (combine m l))) →
      |multiplier ν m l z| ≤ S →
      ∀ j : Fin 2, (∫ σ, |Draw.target o l m (flat ν l) z (stencil m f) j i σ -
        multiplier ν m l z * field ν o (combine m l) f j i σ| ∂π.toMeasure) ≤ ξ := by
  filter_upwards [approximate f (div_pos he hs)] with m hm
  intro π o i l z hπ hz j
  let w := fun x => stair ν l m f x - window ν (combine m l) f x
  have hw (x : Site) (hx : x ∈ box (combine m l)) :
      |w x| ≤ unit ν (combine m l) 1 * (ξ/S) := by
    have hu := unit_nonneg ν (combine m l) zero_le_one
    unfold w
    rw [stair,window,← mul_sub,abs_mul,abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left (hm l x hx) hu
  simp_rw [difference h,abs_mul]
  rw [integral_const_mul]
  exact (mul_le_mul hz (first h hπ (div_pos he hs).le hw j)
    (integral_nonneg fun _ => abs_nonneg _) hs.le).trans_eq (mul_div_cancel₀ _ hs.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair
