module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Localize a signed direction either before or after extracting its spatial amplitude. -/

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

open Source.Insertion (driveTest)

def Focus (P : ℝ) :=
    ∀ {F : Frame} {w : Window} {a d C t : ℝ}
      {f ω g : Point 2 → ℝ} {J : Site → ℝ} {i : Fin 3} {x : Point 2},
      0 < F.ρ → IsBoundedObservable F.A → CompactSource f →
      d ∈ Icc (0:ℝ) 1 → 0 ≤ t → 0 ≤ C →
      Test.Checks (fun h => derivative F w a f ω J i (d • h)) x C →
      Test 1 x g → |derivative F w a f ω J i (t • (d • g))| ≤ P*t*C

theorem focus : ∃ P ≥ (1:ℝ), Focus P := derivative_bound

def value (F : Frame) (w : Window) (a : ℝ) (ω g : Point 2 → ℝ) (J : Site → ℝ) (i : Fin 3) :=
  derivative F w a (profile F w ω) ω J i (driveTest F (profile F w ω) ω g)

variable (h : Ready F S w M a q p D l m e A E X K C α β n)
    (u : Range 1 ρ L c x m) (s : Shape 1 ρ L c ω)

namespace Ready
variable {P γ ζ : ℝ}
include h u s

theorem unsigned (hv : Bridge S n α γ ζ) (hz : 1 ≤ ζ) (hf : Focus P)
    (hg : Test 1 x g) (hj : Suitable F 1 c J) (i : Fin 3) :
    |value F w a ω g J i| ≤ P * (Chart.tariff A * ρ^(9/4:ℝ)) *
      (ζ * (light K C p ρ L ^ 160 * depth c^(-3-β))*high K C ρ L c x^γ) := by

  obtain ⟨y,hy,he⟩ := Chart.drive_test h.optics s u hg h.packet.test
  have hp := Chart.tariff_pos h.optics.price.1
  have hr := u.unit.1
  have hx := Chart.tail_mem u.size c x
  have hm := (Chart.positive h.optics s u h.packet.test).toCompactSource
  obtain ⟨hl,hu,-⟩ := h.contrast u
  have ha : 0 < light K C p ρ L := by linarith only [hl]
  have ht := ha.trans_le hu
  have hd := depth_pos c
  unfold value profile
  rw [he]
  refine hf h.cap h.bounded hm ⟨hx.1.le,hx.2⟩ (by positivity) (by positivity) ?_ hy
  exact fun _ h₁ h₂ h₃ => h.near_derivative u s hv h₁ h₂ h₃ hj i

theorem distant (hv : Bridge S n α γ ζ) (hz : 1 ≤ ζ) (hf : Focus P)
    (hg : Test 1 x g) (hj : Suitable F 1 c J) (i : Fin 3)
    (h₀ : medium K C L c ≤ depth x) :
    |value F w a ω g J i| ≤ P * (Chart.tariff A * ρ^(9/4:ℝ) * Chart.tail L c x) *
      (ζ * (safe K C p ρ L c ^ 77 + 2*Small K C ρ L c x)*high K C ρ L c x^γ) := by
  obtain ⟨y,hy,he⟩ := Chart.drive_test h.optics s u hg h.packet.test
  have hp := Chart.tariff_pos h.optics.price.1
  have hr := u.unit.1
  have hx := (Chart.tail_mem u.size c x).1
  have hm := (Chart.positive h.optics s u h.packet.test).toCompactSource

  obtain ⟨h₁,h₂,-⟩ := h.region u
  have hd := (depth_pos c).trans_le h₁
  have hs := hd.trans_le h₂
  have hh := hs.trans_le (h.covers u).1
  have hv' : 0 ≤ Small K C ρ L c x := by
    have := depth_pos x
    unfold Small
    positivity
  unfold value profile
  rw [he,smul_smul]
  have hi := hf (ω := ω) (w := w) (J := J) (i := i) (a := a)
    (C := ζ * (safe K C p ρ L c ^ 77 + 2*Small K C ρ L c x)*high K C ρ L c x^γ)
    (t := Chart.tariff A * ρ^(9/4:ℝ) * Chart.tail L c x)
    h.cap h.bounded hm (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    (by positivity) (by positivity)
    (fun b h₃ h₄ h₅ => by
      dsimp only
      rw [one_smul]
      exact h.far_derivative u s hv h₃ h₄ h₅ hj i h₀) hy
  rwa [one_smul] at hi

end Ready
end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
