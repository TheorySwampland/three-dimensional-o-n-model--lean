module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Label.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Cover
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! When the arm varies little on a fine cell, the two weighted responses have nearly the ratio of their masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Label

open Finset StatisticalMechanics
open Equator.Window.Ramp.Budget.Plan.Scale
open Critical (RealTest)
open NonGaussian (betaChi)
open Thermal.Dose (arm)
open Recovery.Layer.Match

variable {l d : ℕ} {h ζ a : ℝ} {ψ : RealTest}

private theorem interval {u : Site → ℝ} (hu : ∀ x ∈ box l, 0 ≤ u x)
    (hh : ∀ x ∈ box l, h ≤ arm betaChi (box d) x ∧ arm betaChi (box d) x ≤ (1+ζ)*h) :
    (∑ x ∈ box l, u x)*h ≤ response betaChi (box d) (Recovery.Layer.Match.magnetic (box l) u) ∧
      response betaChi (box d) (Recovery.Layer.Match.magnetic (box l) u) ≤ (∑ x ∈ box l, u x)*((1+ζ)*h) := by
  rw [magnetic_response,sum_mul,sum_mul]
  exact ⟨sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hh x hx).1 (hu x hx),
    sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hh x hx).2 (hu x hx)⟩

private theorem mass_ratio (ν : State) (ψ : RealTest) (l : ℕ) :
    (∑ x ∈ box l, Stair.window ν l ψ x) = mean ψ l * ∑ x ∈ box l, Stair.flat ν l x := by
  unfold Stair.window Stair.flat
  rw [← mul_sum,← mean_mul,sum_const,nsmul_eq_mul]
  ring

private theorem compare_response {X Y M b : ℝ} (hb : 0 ≤ b) (ha : 0 < a) (hζ : 0 < ζ)
    (hz : ζ ≤ 1) (hm : |b-a| ≤ a*ζ) (hx : 0 ≤ X)
    (h₁ : M ≤ X ∧ X ≤ (1+ζ)*M) (h₂ : b*M ≤ Y ∧ Y ≤ (1+ζ)*(b*M)) :
    |Y - a*X| ≤ 3*a*ζ*X := by
  have h : |Y - b*X| ≤ ζ*b*X := by
    rw [abs_le]
    constructor
    · linarith only [h₂.1, mul_le_mul_of_nonneg_left h₁.2 hb,
        mul_le_mul_of_nonneg_left h₁.1 (mul_nonneg hζ.le hb)]
    · linarith only [h₂.2,mul_le_mul_of_nonneg_left h₁.1
        (mul_nonneg (add_nonneg zero_le_one hζ.le) hb)]
  have hb' : b ≤ 2*a := by
    linarith only [(abs_le.mp hm).2,mul_le_mul_of_nonneg_left hz ha.le]
  have hd : |b*X-a*X| ≤ a*ζ*X := by
    rw [← sub_mul,abs_mul,abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right hm hx
  refine (abs_sub_le _ (b*X) _).trans ((add_le_add h hd).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hb' (mul_nonneg hζ.le hx)]

theorem response_close {ν : State} {b V : ℝ} (hn : ∀ x, 0 ≤ ψ x)
    (ha : 0 < a) (hζ : 0 < ζ) (hz : ζ ≤ 1) (hm : |mean ψ l-a| ≤ a*ζ)
    (hu : Profile ν l b V (Stair.flat ν l)) (hv : Profile ν l b V (Stair.window ν l ψ))
    (hh : ∀ x ∈ box l, h ≤ arm betaChi (box d) x ∧ arm betaChi (box d) x ≤ (1+ζ)*h)
    (hx : 0 ≤ response betaChi (box d) (Recovery.Layer.Match.magnetic (box l) (Stair.flat ν l))) :
    |response betaChi (box d) (Recovery.Layer.Match.magnetic (box l) (Stair.window ν l ψ)) -
      a * response betaChi (box d) (Recovery.Layer.Match.magnetic (box l) (Stair.flat ν l))| ≤
      3*a*ζ * response betaChi (box d) (Recovery.Layer.Match.magnetic (box l) (Stair.flat ν l)) := by
  have hb : 0 ≤ mean ψ l :=
    div_nonneg (sum_nonneg fun _ _ => hn _) (volume_pos l).le
  have h₁ := interval hu.weights hh
  have h₂ := interval hv.weights hh
  rw [mass_ratio,mul_assoc (mean ψ l)] at h₂
  apply compare_response hb ha hζ hz hm hx (M := (∑ x ∈ box l, Stair.flat ν l x)*h)
  · exact ⟨h₁.1,h₁.2.trans_eq (by ring)⟩
  exact ⟨h₂.1,h₂.2.trans_eq (by ring)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Label
end
