module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Chart
import Mathlib.Tactic.Linarith

/-! The starting box fits strictly inside the old lower half. The last one contains the enlarged lower half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move

open MeasureTheory Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump
open Arm.Slot (charge charge_eq)

variable {r d w q t H : ℝ} {z : ℂ} {E : Set ℂ}

def tray (a b t H : ℝ) : Set ℂ :=
  {z | -a < z.re ∧ z.re < b ∧ -H < z.im ∧ z.im < t*z.re}

def Near (r d q t : ℝ) (E : Set ℂ) : Prop :=
  (∀ z ∈ E, |z.re| ≤ (1-d)*r-d*r/2 ∧ |z.im - t*z.re| ≤ 2*q*r) ∧
  ((∀ z ∈ E, t*z.re ≤ z.im) ∨ (∀ z ∈ E, z.im < t*z.re))

namespace Scale

variable (p : Scale r d w q t H)
include p

theorem bar_mem (hx : |((lineAt t).place z).re| < w)
    (hy : |((lineAt t).place z).im| < q*r) :
    |z.re| ≤ (1-d)*r-d*r/2 ∧ |z.im - t*z.re| ≤ 2*q*r := by
  have hc := (coord_bound t z).2.2
  have hs : (lineAt t).stretch ≤ 2 := by
    have hh := (lineAt t).stretch_sq
    change (lineAt t).stretch ^ 2 = 1 + t^2 at hh
    nlinarith only [sq_abs t,pow_le_pow_left₀ (abs_nonneg _) p.slope 2,hh]
  have hu := mul_le_of_le_one_left (abs_nonneg ((lineAt t).place z).im)
    (p.slope.trans (by norm_num : (1:ℝ)/256 ≤ 1))
  refine ⟨?_,hc.trans ?_⟩
  · linarith only [(re_bound t z).2,hu,hx,p.width,p.thin,p.gap,hy]
  exact (mul_le_mul hy.le hs (lineAt t).stretch_pos.le
    (mul_pos p.height p.radius).le).trans_eq (by ring)

theorem near_above : Near r d q t (above t w (q*r)) := by
  refine ⟨?_,.inl (fun _ hz => above_side hz)⟩
  intro z hz
  change (lineAt t).place z ∈ Flat.bar w (q*r) at hz
  exact p.bar_mem hz.1 (by
    rw [abs_of_nonneg hz.2.1]
    exact hz.2.2)

theorem near_below : Near r d q t (below t w (q*r)) := by
  refine ⟨?_,.inr (fun _ hz => below_side hz)⟩
  intro z hz
  change -(lineAt t).place z ∈ Flat.bar w (q*r) ∩ {u : ℂ | 0 < u.im} at hz
  have hx := hz.1.1
  rw [Complex.neg_re,abs_neg] at hx
  refine p.bar_mem hx ?_
  rw [abs_of_neg ((lower_iff ..).mpr (below_side (show z ∈ below t w (q*r) from hz)))]
  exact hz.1.2.2

theorem start :
    tray ((1-d)*r) ((1-d)*r) t H ⊆ (lineAt t).place ⁻¹' Flat.bottom r r := by
  rintro z ⟨hx,hx',hy,hy'⟩
  have h₁ : |z.re| < (1-d)*r := abs_lt.mpr ⟨hx,hx'⟩
  have h₂ := p.drift (x := z.re)
    (by linarith only [h₁,p.half_span.2,p.radius])
  have h₃ : |z.im| < 3*r/4 := abs_lt.mpr
    ⟨by linarith only [hy,p.depth.2],
      by linarith only [hy',(abs_le.mp h₂).2,p.half,p.radius]⟩
  have h₄ : |t| * |z.im| ≤ d*r/64 := by
    rw [← abs_mul]
    exact p.drift (by linarith only [h₃,p.radius])
  refine ⟨⟨(re_bound t z).1.trans_lt ?_,(coord_bound t z).1.trans_lt ?_⟩,
    (lower_iff t z).mpr hy'⟩
  · linarith only [h₁,h₄,p.gap]
  rw [← abs_mul]
  linarith only [h₂,h₃,p.half,p.radius]

theorem finish :
    (lineAt t).place ⁻¹' Flat.bottom (2*r) (2*r) ⊆ tray (4*r) (4*r) t (H+5*r) := by
  rintro z ⟨⟨hx,hy⟩,hy'⟩
  have a := mul_le_mul_of_nonneg_left hx.le (abs_nonneg t)
  have b := mul_le_mul_of_nonneg_left hy.le (abs_nonneg t)
  have c := mul_le_mul_of_nonneg_right p.slope (show 0 ≤ 2*r by linarith only [p.radius])
  have hx' : |z.re| < 4*r := by linarith only [p.radius,(re_bound t z).2,hx,b,c]
  have hu : |z.im| < H+5*r := by
    linarith only [p.radius,p.depth.1,(coord_bound t z).2.1,hy,a,c]
  exact ⟨(abs_lt.mp hx').1,(abs_lt.mp hx').2,(abs_lt.mp hu).1,(lower_iff ..).mp hy'⟩

theorem central (h : Near r d q t E) (hz : z ∈ E) :
    |z.re| < (1-d)*r ∧ -H+r/4 < z.im ∧ |z.im - t*z.re| ≤ 2*q*r := by
  obtain ⟨hx,hy⟩ := h.1 z hz
  have ht := p.drift (x := z.re)
    (by linarith only [hx,p.half_span.2,p.radius,p.gap])
  exact ⟨by linarith only [hx,p.gap], by
    linarith only [(abs_le.mp ht).1,(abs_le.mp hy).1,p.thin,p.half,p.depth.1,p.radius],hy⟩

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move
end
