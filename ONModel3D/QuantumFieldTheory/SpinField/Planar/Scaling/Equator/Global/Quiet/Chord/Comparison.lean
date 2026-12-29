module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Trail
public import UniqueCFT.Entropy.Repair.Motion
import Mathlib.Tactic.Linarith

/-! Compare the infinite two-wing pressure and the actual finite
arc pressure at the same site of the same ordered strip. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop.Probe

variable {p N t u θ b M : ℝ} {j : End} {S : Finset Sweep.Site → ℝ}

theorem trail_match (hp : Small p) (hb : p ≤ 1/100000)
    (hN : 0 < N) (ht : t ∈ range p j)
    (hu : u ∈ Ioc 0 (π/2)) (hv : 32*p ≤ u/10)
    (h : MeasurableSet (trail j (ratio p j t*(N*t)) (N*t) u)) :
    Matches p N t (motion p N t ⁻¹' trail j (ratio p j t*(N*t)) (N*t) u) := by
  obtain ⟨hr,hR,_,hs⟩ := chart_radius hp hN ht
  apply recognize hp hb hN ht h (le_refl (32*p))
  intro w hw
  rw [trail_local hN hr hR hu (hw.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hb]) hN.le)) (hw.trans (mul_le_mul_of_nonneg_right hv hN.le)),hs]

theorem move_pressure (S : Finset Sweep.Site → ℝ) (p N t : ℝ) (A : Set ℂ) (z : ℂ) :
    TwoSided.pressure S (motion p N t ⁻¹' A) z =
    TwoSided.pressure S A (motion p N t z) := by
  conv_rhs => rw [motion,map_sub,sub_eq_add_neg]
  exact (TwoSided.pressure_motion S _ _ (by
    intro w
    rw [Set.mem_preimage,motion,map_sub,sub_eq_add_neg]) z).symm

theorem tip_price (hp : Small p) (hb : p ≤ 1/100000)
    (hN : 0 < N) (ht : t ∈ range p j)
    (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hu : u ∈ Ioc 0 (π/2)) (hv : 32*p ≤ u/10)
    (hw : 32*p ≤ tan (b/2)^2/5)
    (h : MeasurableSet (trail j (ratio p j t*(N*t)) (N*t) u))
    (hθ : θ ∈ Ioo 0 (p/200)) :
    let r := N*t
    let R := ratio p j t*r
    |TwoSided.pressure S (trail j R r u) (Front.point r (-θ)) -
      TwoSided.pressure S (wings j R r b) (Front.point r (-θ))| ≤
      (panel hp hb hN j).majorant S (Front.point r (angle p t-θ)) := by
  have hh := arc_root hp hN ht hθ
  have hm := majorant hp hb hN ht hs he (trail_match hp hb hN ht hu hv h)
    (wings_match hp hb hN ht hw) hh.1 hh.2
  rw [move_pressure,move_pressure,motion_root] at hm
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
