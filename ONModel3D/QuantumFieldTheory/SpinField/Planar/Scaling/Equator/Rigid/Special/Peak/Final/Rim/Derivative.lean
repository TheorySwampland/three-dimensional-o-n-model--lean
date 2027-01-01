module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rim.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Dilation.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Apply the scalar variation at one phase with an error
uniform over the moving unit-time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Rim

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Source.Lattice (siteAt)
variable {f g : Point 2 → ℝ} {x y : Point 2} {B C D K : ℝ} {n : ℕ}

open Equator.Quiet.Profile.Insertion (kernel kernel_zero)
variable {E h M D₀ E₀ : ℝ} {c : Point 2}

variable {J ε : ℝ}

theorem Data.ward (a : Data F w B E h t s c)
    (ht : exp t ≤ E) (hr : Boundary.Room w B E D₀ E₀ M)
    (hk : 1 ≤ K) (hc : Boundary.Controlled K) (hj : Boundary.cost K E h ≤ D₀) :
    Variation.Data F (B^2) D₀ E₀ M
      (Single.window w c) (Single.length t s c) (Pole.sensor h t c) := by
  have hp := price a.small a.light.time c a.light.one hk hc
  refine ⟨Boundary.regular a.constant a.light ht hr a.light.center,
    fun _ hy => Boundary.optical a.light ht hr hy,Dilation.window w c,
    (Phase.window a.edge.pos c).2,Dilation.sensor_smooth h t c,
    fun x => (hp.2.1 x).trans hj,?_⟩
  intro x y
  rw [dist_eq_norm]
  exact (hp.2.2 x y).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))

theorem Data.derivative (a : Data F w B E h t s c)
    (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (ht : t ≤ 1) (he : exp t ≤ E) (hr : Boundary.Room w B E D₀ E₀ M)
    (hk : 1 ≤ K) (hc : Boundary.Controlled K) (hj : Boundary.cost K E h ≤ D₀)
    (hb : 0 ≤ J) (hJ : Separated F (B^2) J)
    (hv : Variation.Estimate F w (B^2) D₀ E₀ M ε) :
    |Dilation.rate F w h t s c - Phase.rate F w h t s c| ≤
      ε + loss B E J * w.f^(-(1/4:ℝ)) :=
  Dilation.estimate a.constant.free hρ hA a.edge.pos a.light.pos.le a.away hv
    (a.ward he hr hk hc hj) (a.offset.trans (a.light.one.trans
      ((le_mul_of_one_le_left (zero_le_one.trans a.light.one) one_le_two).trans hr.shift)))
    (a.bound hρ ht hb hJ)

open Construction.Response.Cell (cube)

theorem averaged (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hν : IsFreeBoundaryState betaChi F.ν) (hf : 0 < w.f) (hL : 0 < w.L)
    (ht : ∀ t ∈ Icc (0:ℝ) 1, exp t ≤ E)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ cube, Data F w B E h t s (Phase.offset F y))
    (hr : Boundary.Room w B E D₀ E₀ M)
    (hk : 1 ≤ K) (hc : Boundary.Controlled K) (hj : Boundary.cost K E h ≤ D₀)
    (hb : 0 ≤ J) (hJ : Separated F (B^2) J)
    (hv : Variation.Estimate F w (B^2) D₀ E₀ M ε) :
    |Pole.H F w h 0 s - Pole.H F w h 1 s - ∫ t in (0:ℝ)..1, Phase.averaged F w h t s| ≤
      ε + loss B E J * w.f^(-(1/4:ℝ)) := by
  have hs := (hd 0 ⟨le_rfl,zero_le_one⟩ 0 (by simp [cube])).light.pos
  exact Dilation.averaged hν hρ hA hf hs.le hL fun t h₀ y hy =>
    (hd t h₀ y hy).derivative hρ hA h₀.2 (ht t h₀) hr hk hc hj hb hJ hv

end Rim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
