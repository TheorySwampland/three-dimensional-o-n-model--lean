module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer the centered real response for the locally scaled direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable (h : Ready F S w M a q p D l m e A E X K C α β n)
    (u : Range 1 ρ L c x m) (s : Shape 1 ρ L c ω)

namespace Ready
include h

variable {γ ζ : ℝ}

include u

theorem contrast : 2000 ≤ light K C p ρ L ∧
    light K C p ρ L ≤ high K C ρ L c x ∧ depth c ≤ high K C ρ L c x := by
  obtain ⟨h₁,h₂,h₃,-⟩ := h.region u
  have hv := (h.covers u).1
  exact ⟨h.start.trans (h.outer_size u).1,h₃.trans hv,h₁.trans (h₂.trans hv)⟩

theorem short_price :
    (high K C ρ L c x)^(-(4:ℝ)) ≤ light K C p ρ L ^ 160 * depth c^(-3-β) := by
  obtain ⟨hl,-,h₂⟩ := h.contrast u
  have hc := depth_pos c
  have hb := h.holder
  exact (rpow_le_rpow_of_nonpos hc h₂ (by norm_num : -(4:ℝ) ≤ 0)).trans
    ((rpow_le_rpow_of_exponent_le (depth_one c) (by linarith only [hb.2] : -(4:ℝ) ≤ -3-β)).trans
      (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by linarith only [hl] : 1 ≤ light K C p ρ L))))

include s

theorem near_derivative (hv : Bridge S n α γ ζ)
    (hg : Test 1 x g) (hn : 0 ≤ g) (hb : Test.Narrow g)
    (hj : Suitable F 1 c J) (i : Fin 3) :
    |derivative F w a (profile F w ω) ω J i (Chart.tail L c x • g)| ≤
      ζ*(light K C p ρ L ^ 160 * depth c^(-3-β))*high K C ρ L c x^γ := by

  have ht := Chart.tail_mem u.size c x
  have hy := hg.shrink ⟨ht.1.le,ht.2⟩
  have hi : 0 ≤ Chart.tail L c x • g :=
    fun y => mul_nonneg ht.1.le (hn y)
  have hm : Test.Narrow (Chart.tail L c x • g) := by
    obtain ⟨z,hz⟩ := hb
    exact ⟨z,fun y he => hz (fun h => he (by simp [h]))⟩
  exact h.gain u s hv hy hi hm hj i (h.short_price u) (fun _ hu =>
    h.long_range u s hg hn hu hj i)

theorem far_derivative (hv : Bridge S n α γ ζ)
    (hg : Test 1 x g) (hn : 0 ≤ g) (hb : Test.Narrow g)
    (hj : Suitable F 1 c J) (i : Fin 3) (he : medium K C L c ≤ depth x) :
    |derivative F w a (profile F w ω) ω J i g| ≤
      ζ*(safe K C p ρ L c ^ 77 + 2*Small K C ρ L c x)*high K C ρ L c x^γ := by
  obtain ⟨h₀,h₁,-⟩ := h.region u
  have hs := ((depth_one c).trans h₀).trans h₁
  have hh := hs.trans (h.covers u).1
  have hm : 0 ≤ Small K C ρ L c x := by
    have hz := (depth_one c).trans h₀
    have hx := depth_one x
    have hr := u.unit.1
    unfold Small
    positivity
  have hp := (rpow_le_one_of_one_le_of_nonpos hh (by norm_num : -(4:ℝ) ≤ 0)).trans
    ((one_le_pow₀ (n := 77) hs).trans (le_add_of_nonneg_right (mul_nonneg zero_le_two hm)))
  exact h.gain u s hv hg hn hb hj i hp (fun _ hu => h.far u s hg hn hu hj i he)

end Ready
end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
