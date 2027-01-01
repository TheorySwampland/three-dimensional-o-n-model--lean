module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Set a common exponential rate after all geometric
operations and before the physical single-hole estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Band

variable {V : Type*} [NormedAddCommGroup V]

structure Bound (p : Chart) (E : ℝ) (f : Point 2 → V) : Prop where
  value : ∀ y, p.domain y → ‖f y‖ ≤ E
  slope : ∀ y, p.domain y → ∀ z, p.domain z → ‖f y-f z‖ ≤ E*‖y-z‖

theorem eventual_price {P : ℝ → ℝ} (h : Moderate P) :
    ∀ᶠ K : ℝ in atTop, ∀ m ≥ (1:ℝ), P (exp m) ≤ exp (K*m) := by
  obtain ⟨K,hk,hb⟩ := h.control
  filter_upwards [eventually_ge_atTop (2*K)] with J hj
  intro m hm
  have hp := zero_le_one.trans hm
  have hh : K ≤ exp (K*m) :=
    (le_mul_of_one_le_right (zero_le_one.trans hk) hm).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine (hb m hp).trans ((mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hj hp]

theorem Regular.eventual {f : Chart → Point 2 → V} (hf : Regular f) :
    ∀ᶠ K : ℝ in atTop, ∀ p : Chart, Bound p (exp (K*p.n)) (f p) := by
  obtain ⟨P,hp,h⟩ := hf
  filter_upwards [eventual_price hp] with K hk
  exact fun p => ⟨fun y hy => ((h p).1 y hy).trans (hk _ p.deep),
    fun y hy z hz => ((h p).2 y hy z hz).trans
      (mul_le_mul_of_nonneg_right (hk _ p.deep) (norm_nonneg _))⟩

namespace Chart

def density (p : Chart) (y : Point 2) :=
  Spatial.density p.n p.t p.s (p.x y) p.u / jacobian p.t p.s (p.x y) p.u

def position (p : Chart) (y : Point 2) := Spatial.center p.t p.s (p.x y) p.u

def clock (p : Chart) (y : Point 2) := Spatial.time p.t p.s (p.x y) p.u

def breadth (p : Chart) := Spatial.width p.t p.s p.u

structure Price (p : Chart) (E : ℝ) : Prop where
  room : 12*p.R^2 ≤ E
  clock : Bound p E p.clock
  center : Bound p E p.position
  weight : Bound p E p.density
  width : Bound p E p.breadth
  inverse : Bound p E (fun y => (p.breadth y)⁻¹)
  duration : ∀ y, p.domain y → exp (p.clock y) ≤ E

end Chart

theorem eventual : ∀ᶠ K : ℝ in atTop, ∀ p : Chart, p.Price (exp (K*p.n)) := by
  have hm := (Moderate.constant (show (0:ℝ) ≤ 12 by norm_num)).mul
    (Moderate.variable_price.pow 2)
  filter_upwards [eventual_price hm,local_time.eventual,center.eventual,density.eventual,
    width.eventual,inverse_width.eventual,(clock.mul vertical).eventual]
    with K hr ht hc hd hw hi hh
  refine fun p => ⟨hr _ p.deep,ht p,hc p,hd p,hw p,hi p,fun y hy => ?_⟩
  have h := (hh p).value y hy
  rw [Chart.clock,Spatial.time,exp_add,exp_log (U_pos p.pos.le ..)]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans h)

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
