module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two interior times of a common visit have comparable clearance
from its ends. Their scalar primitives agree on a smaller interval
of walls after conversion to the first time's units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open Critical NonGaussian Set Real
open Stress.Fixed Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter
open Selection.Observation.Estimate
open Discrete (Raw vector signal signal_nonneg)
open Selection.Speed (spacing)
open Peak Peak.Curvature
open Peak.Wall (Template Table)

variable {β L R t s : ℝ}

theorem scale_half (hβ : 0 < β) (hβ' : β+β ≤ 1) (hL : 0 ≤ L) (ht : L ≤ t)
    (hs : |s-t| ≤ scale β L R t/2) :
    scale β L R t/2 ≤ scale β L R s := by
  have h₁ : scale β L R t ≤ t-L := (min_le_right ..).trans (min_le_left ..)
  have h₂ : scale β L R t ≤ R-t := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨h₃,h₄⟩ := abs_le.mp hs
  have h₅ : t ≤ 2*s := by linarith only [hL,h₁,h₃]
  have h₆ := rpow_le_rpow (hL.trans ht) h₅ (add_pos hβ hβ).le
  have hs₀ : 0 ≤ s := by linarith only [hL,ht,h₅]
  rw [mul_rpow zero_le_two hs₀] at h₆
  have h₇ : (2:ℝ)^(β+β) ≤ 2 := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hβ'
  have hp : scale β L R t ≤ 2*s^(β+β) :=
    (min_le_left ..).trans (h₆.trans (mul_le_mul_of_nonneg_right h₇ (rpow_nonneg hs₀ _)))
  exact le_min (by linarith only [hp])
    (le_min (by linarith only [h₁,h₃]) (by linarith only [h₂,h₄]))

def Control.margin (g : Control) := g.c/32

theorem Control.margin_pos (g : Control) : 0 < g.margin := div_pos g.rate (by norm_num)

structure Aligned (g : Control) (ν : Grid.Law) (Y : ℝ → FieldLaw 2) (O : Set (FieldLaw 2))
    (β T H : ℝ) (A : ℝ → ℝ → ℝ → Observable) : Prop where
  cost : 0 < H
  compare : ∀ L R, T ≤ L → (∀ z ∈ Icc L R, Y z ∈ O) →
    ∀ t, 2*(g.span/g.c) ≤ t-L → 2*(g.span/g.c) ≤ R-t →
      let d := g.margin * scale β L R t
      ∀ s, |s-t| ≤ d/16 → ∀ y, |y-t| ≤ d/16 →
        let X := A L R t - inUnit t s (A L R s)
        Reading ν (exp (t-d)/2) X ∧ prediction X ⌊exp y⌋₊ ≤ H * exp (-d)

variable {ν : Grid.Law} {U : ℝ → Raw} {W : Template (signal U)} {g : Control}
    {α κ ξ t₀ K T : ℝ} {Y : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)}
    {A : ℝ → ℝ → ℝ → Observable}

theorem Family.align (f : Family g ν Y O (fun t => vector (spacing t) (U t)) (signal U) t₀ β T A)
    (hν : IsFreeBoundaryState betaChi ν) (h : Table U W α κ ξ t₀ K)
    (hi : Discrete.Change.Interval U α κ ξ) (hβ : β+β < ξ) :
    ∃ S ≥ T, Aligned g ν Y O β S (g.comparison (g.allowance (K+2))) A := by
  obtain ⟨S,hS,hc⟩ := f.common hν h hi hβ
  have hK := (signal_nonneg U t₀).trans (h.cap _ le_rfl)
  have hh := g.allowance_pos (add_nonneg hK zero_le_two)
  refine ⟨S,hS,g.comparison_pos hh,?_⟩
  intro L R hL hY t hl hu d s hs y hy
  have h₀ := (div_pos g.span_pos g.rate).le
  have ht : T ≤ L := hS.trans hL
  have hl₀ : 0 ≤ L := (zero_le_one.trans f.access.start).trans ht
  have htl : L ≤ t := by linarith only [hl,h₀]
  have htu : t ≤ R := by linarith only [hu,h₀]
  have hm : 0 ≤ scale β L R t := le_min (rpow_nonneg (hl₀.trans htl) _)
    (le_min (sub_nonneg.mpr htl) (sub_nonneg.mpr htu))
  have h₁ : scale β L R t ≤ t-L := (min_le_right ..).trans (min_le_left ..)
  have h₂ : scale β L R t ≤ R-t := (min_le_right ..).trans (min_le_right ..)
  have hd : 0 ≤ d := mul_nonneg g.margin_pos.le hm
  have he : 32*d = g.c * scale β L R t := by unfold d Control.margin; ring
  have hdm : d ≤ scale β L R t := by
    linarith only [he,hm,mul_le_of_le_one_left hm (g.rate_le ⟨g.rate,le_rfl⟩)]
  have hs' := scale_half (R := R) f.power (hβ.trans h.unit).le hl₀ htl
    (hs.trans (by linarith only [hdm,hd]))
  have h₃ := mul_le_mul_of_nonneg_left hs' g.rate.le
  rw [← mul_div_assoc,← he] at h₃
  have hst := abs_le.mp hs
  refine f.access.agree (s := s) (t := t) (A := A L R t) (B := A L R s)
    (V := fun x => vector (spacing x) (U x)) hh.le hd
    (by linarith only [ht,h₁,hdm]) (fun x hx => hY _ ⟨by linarith only [hx.1,h₁,hdm],
      by linarith only [hx.2,h₂,hdm]⟩) ?_ hy
  intro x hx
  constructor
  · exact hc _ _ hL hY t (by linarith only [hl,h₀]) (by linarith only [hu,h₀])
      d hd (by linarith only [hd,he]) x (abs_le.mpr
        ⟨by linarith only [hx.1,hd],by linarith only [hx.2,hd]⟩)
  exact hc _ _ hL hY s (by linarith only [hl,h₀,hst.1,hdm,h₁])
    (by linarith only [hu,h₀,hst.2,hdm,h₂]) d hd (by linarith only [hd,h₃]) x
    (abs_le.mpr ⟨by linarith only [hx.1,hst.2,hd],by linarith only [hx.2,hst.1,hd]⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
end
