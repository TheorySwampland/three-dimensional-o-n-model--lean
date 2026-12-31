module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Terminal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Window
import Mathlib.Tactic.Linarith

/-! The incoming and outgoing shoulders of a straight strip
are read before and after the turn, respectively. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Strip

open Metric Set
open Strong.Edge (band)
open Strong.Taper (real_re band_frame)
open Pivot (strip swing)

variable {D W : Set ℂ} {r l s g t a : ℝ} (p : Pivot.Strip D W r l s g)
include p

theorem interior_sides (ht : t ∈ Ioc 0 (r-r/10000))
    (ha : a ∈ Icc (t/10^12) (t/10^6))
    (h₁ : Shoulder D (t:ℂ) 1 a (-1))
    (h₂ : Shoulder (Pivot.swing D l) (t:ℂ) 1 a 1) :
    Sides (Pivot.strip D W r l t) (t:ℂ) 1 a := by
  have hp : 0 < a := by linarith only [ha.1,ht.1]
  have hh := p.interior_ball ht ha.2
  refine ⟨hp,p.strip_open _,fun _ => p.flat (Complex.ofReal_im _) hp ?_ hh,?_⟩
  · rw [Complex.norm_real,Real.norm_of_nonneg ht.1.le]
    linarith only [ha.1]
  intro e he
  have hi (z : ℂ) (hz : z ∈ band (t:ℂ) 1 a e) :=
    hh (mem_ball.mpr (band_frame he hp hz))
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl
  · refine Shoulder.change h₂ fun z hz => p.turned (hi z hz).1 (hi z hz).2 (.inr ?_)
    have hx := hz.1.1
    rw [real_re,Complex.ofReal_re] at hx
    linarith only [hx,hp]
  refine Shoulder.change h₁ fun z hz => p.original (hi z hz).1 (hi z hz).2 ?_
  have hx := hz.1
  rw [real_re,Complex.ofReal_re] at hx
  exact ⟨by linarith only [hx.2,ha.2,ht.1],by linarith only [hx.1,hp]⟩

theorem last_sides (ht : t ∈ Ioc 0 (g/100))
    (h : ∀ e : ℝ, |e| = 1 → Shoulder (Pivot.swing D l) 0 1 t e) :
    Sides (Pivot.strip D W r l t) 0 1 t := by
  have hi : ball (0:ℂ) (24*t) ⊆ W ∩ ball 0 r :=
    subset_inter ((ball_subset_ball (by linarith only [ht.2,p.positive])).trans p.pivot)
      (ball_subset_ball (by linarith only [ht.2,p.inside,p.small,ht.1]))
  refine ⟨ht.1,p.strip_open _,fun _ => p.flat Complex.zero_im ht.1 ?_ hi,?_⟩
  · rw [norm_zero]
    linarith only [ht.1]
  intro e he
  refine Shoulder.change (h e he) fun z hz => ?_
  have hh := hi (mem_ball.mpr (band_frame he ht.1 hz))
  refine p.turned hh.1 hh.2 ?_
  have hx := hz.1.1
  rw [real_re,Complex.zero_re] at hx
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl
  · exact .inr (by linarith only [hx,ht.1])
  exact .inl (by linarith only [hx,ht.1])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Strip
end
