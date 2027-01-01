module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Spend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the inner annuli the bound on the center follows from the
physical cutoff, so the same range of field lengths is admissible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}


variable {s τ Y Z k a H D C J K ε A A' : ℝ} {m : ℕ}
open Raw.Radial (Variables speed length amount reserve budget)
open Raw.Radial.Data (rate decay)

variable {q r L W : ℝ}
variable {M B T : ℝ} {d' : Data}

structure Access (d : Data) (C K ε a M : ℝ) (m : ℕ) : Prop where
  valid : d.Valid
  ready : d.ready C K ε a m
  active : d.Windowed M
  mask : Unmasked d
  lower : exp (-(d.n/8)) ≤ d.s

namespace Access
variable (e : Access d C K ε a M m)
include e

theorem depth : deep d := ⟨e.active.deep,e.lower⟩

theorem narrow : d.h ≤ d.s^4 := by
  have hb := pow_le_pow_left₀ (exp_pos _).le e.active.curve.1 4
  rw [← exp_natCast_mul] at hb
  norm_num at hb
  exact e.active.small.trans (by simpa only [mul_neg] using hb)

theorem bounded (hs : d.s ≤ 1) : Profile.span d.s ≤ d.upper := by
  rw [span_eq e.valid.curve hs,Data.upper,← one_div]
  exact div_le_div_of_nonneg_right (by linarith only [e.active.large]) (sqrt_nonneg _)

theorem eligible_patch (b : Box d u R ℓ x) :
    Admissible (tile d u R x) (unit d u x) ℓ M (aim d x) := by
  have hr : R ≤ 10*d.upper := by
    have ht := (le_self_pow₀ (by linarith only [b.large] : 1 ≤ ℓ)
      (by decide : (2:ℕ) ≠ 0)).trans (b.length.trans (e.bounded b.one))
    linarith only [ht,b.small,b.large]
  have hh := e.active.fit (u := u) e.valid.time hr b.center.2
  have hc : (tile d u R x).Band (exp (3*d.n)) :=
    ⟨hh.unit,hh.time,hh.curve,hh.center⟩
  apply b.admissible
  have hv := hc.range (Tile.single b.wide) rfl e.active.room
  rw [← width_one e.valid.curve b.one]
  exact hv

theorem covered (h : Index s ℓ k) (hl : s/2 ≤ d.s) (hu : d.s ≤ s)
    (hc : Account d.F d.w D J B a M Y Z m) (hd : D ≤ ℓ) (hj : 1 ≤ J) (hb : 1 ≤ B)
    (hr : 0 < R) (he : R ≤ ℓ/10^7) :
    Covered d R ℓ D (error d.s ℓ J Y a m) (main ℓ B Z a) := by
  have hi := (half_pos h.curve).trans_le hl
  refine ⟨e.valid,e.mask,e.depth,by linarith only [h.large],hr,he,error_nonneg hi h.positive hj Y a m,
    main_nonneg h.positive hb Z a,?_⟩
  intro u ht x hx
  have b : Box d u R ℓ x :=
    ⟨e.valid,ht,by linarith only [h.large],(mul_le_mul_of_nonneg_right hu (pow_pos h.positive 4).le).trans
      h.curvature,hr,he,hx,e.narrow⟩
  exact ⟨b,hc (e.eligible_patch b) hd⟩

theorem remote (h : Index s ℓ k) (hl : s/2 ≤ d.s) (hu : d.s ≤ s)
    (hc : 1 ≤ C) (hk : 1 ≤ K) (hp : 0 < ε) (he : ℓ/10^7 ≤ R) :
    Remote d C K ε a R ℓ m :=
  ⟨e.valid,e.ready,hc,hk,hp,hu.trans h.upper,by linarith only [he,h.large],
    h.positive,by linarith only [he],(h.length hl hu).1⟩

end Access
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
