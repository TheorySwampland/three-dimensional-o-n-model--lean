module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Tie
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Tip.Order.Subarc
public import UniqueCFT.Entropy.Loop.ForceFinite
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! Read the desired part of the first circular cap and dominate
its two pressure values by the ordered strip at that point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Filter MeasureTheory Loop.Probe

variable {p N t θ M : ℝ} {j : End} {z : ℂ} {A B : Set ℂ}
    {S : Finset Sweep.Site → ℝ}

theorem arc_root (hp : Small p) (hN : 0 < N) (ht : t ∈ range p j)
    (hθ : θ ∈ Ioo 0 (p/200)) :
    let z := Front.point (N*t) (angle p t-θ)
    z.re ∈ Ioo 0 (span p N) ∧ roof p N t z.re = z.im := by
  have ht' := hp.positive ht
  have h₁ := deflection hp ht
  have hγ : 0 < angle p t-θ := by linarith only [h₁.1,hθ.2,hp.pos]
  have hγ' : angle p t < π/2 := by linarith only [h₁.2,hp.bound,pi_gt_three]
  have hm := strictMonoOn_sin
    (show angle p t-θ ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith only [pi_pos,hγ],by linarith only [hγ',hθ.1]⟩)
    (show angle p t ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith only [pi_pos,hγ,hθ.1],hγ'.le⟩) (sub_lt_self _ hθ.1)
  have hc := cos_nonneg_of_mem_Icc (show angle p t-θ ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith only [pi_pos,hγ],by linarith only [hγ',hθ.1]⟩)
  have hu : t*sin (angle p t-θ) < meet p t := mul_lt_mul_of_pos_left hm ht'
  dsimp only [Front.point]
  constructor
  · rw [mul_assoc]
    exact ⟨mul_pos hN (mul_pos ht' (sin_pos_of_pos_of_lt_pi hγ
      (by linarith only [hγ',hθ.1,pi_pos]))),
      mul_lt_mul_of_pos_left (hu.trans (meet_mem hp ht).2) hN⟩
  rw [roof,mul_assoc N t (sin _),mul_div_cancel_left₀ _ hN.ne',
    profile_front hu.le,front,pin,sin_zero,cos_zero,mul_zero,add_zero,lift_angle ht'.ne' hc]
  ring

theorem majorant (hp : Small p) (hb : p ≤ 1/100000) (hN : 0 < N)
    (ht : t ∈ range p j) (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hA : Matches p N t A) (hB : Matches p N t B)
    (hx : z.re ∈ Ioo 0 (span p N)) (hy : roof p N t z.re = z.im) :
    |TwoSided.pressure S A z - TwoSided.pressure S B z| ≤
      (panel hp hb hN j).majorant S z := by
  have hz := in_band hp hb hN ht hx hy
  let P := panel hp hb hN j
  have hh := Anchor.Fits.bound (hA.fits hp hb hN ht hz hy)
    (hB.fits hp hb hN ht hz hy) hs.submod hs.site P.ha P.hb P.hd P.clock
    (untied hp hb hN hz)
  change _ ≤ P.majorant S z
  have hz' : z ∈ P.active := hz
  rw [Tip.Panel.majorant,indicator_of_mem hz']
  let o := Anchor.byTime P.time P.clock
  change _ ≤ o.loss S P.active P.lower P.upper z at hh
  rw [Anchor.Order.loss,TwoSided.finite_pressure hs.submod hs.site he (o.window P.ha P.hb _),
    TwoSided.finite_pressure hs.submod hs.site he (o.reverse.window P.ha P.hd _)] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
