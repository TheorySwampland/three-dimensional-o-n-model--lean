module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In a neighborhood of the directional probe the price depends on
the smaller of the distances to the origin and to that probe.
The innermost ball uses the fixed charge without a transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

open Equator.Quiet.Profile.Price (Paid)
open Source.Expansion (counter counter_nonneg counter_le)
open Source.Tail.Remove (Charged)
open Moment.Endpoint (sensor)
open QFTInfra.LatticeMaximalCorrelation (shift)
variable {S : Shell F.ν A G} {q p D l b r d H U X : ℝ} {z : Site}

open Source.Tail.Band (Allow)
open Source.Tail.Remove (Watch Observer)
open Source.Tail.Outer (hole)
variable {V N R n η : ℝ}

variable {k φ : ℝ} {m : Endpoint.Mode}
open Source.Insertion (cov)
open Source.Tail.Outer (Estimate)

open Moment.Scale (signal thin outer)
variable {T E C : ℝ}

namespace Zone

variable (h : Zone F S w M a q p D l b U δ f ω z k H (signal δ E k))
    (hC : Budget S b U H δ T L C)
    (hk : Scale.Range δ k) (hE : 1 ≤ E) (hr : 1 ≤ r)
include h hC hk hE hr

omit hE in
theorem innermost (ht : r ≤ T) (m : Endpoint.Mode) :
    |Endpoint.pair F a w.u w.v z f ω m| ≤ C * Scale.inner δ E k r := by
  have hp := hk.pos
  have h₁ := one_pos.trans_le hr
  have h₂ : 0 ≤ Scale.inner δ E k r := by unfold Scale.inner; positivity
  have h₃ : 0 ≤ S.D*bound S b H^2 := mul_nonneg S.separate.pos.le (sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_left (hk.close (H := E) hr ht) h₃
  refine (h.near m).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hC.initial h₂))
  exact le_trans (le_of_eq (by ring)) (hm.trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) h₂)))

theorem away (hR : 10^10 ≤ r) (ht : r ≤ k) (hm : m.2 = false)
    (hg : G.cost*10^33 ≤ r^δ) (hd : Dose F f z r (thin δ k) S.σ) :
    |Endpoint.pair F a w.u w.v z f ω m| ≤ C * Scale.inner δ E k r := by
  have hp := hk.pos
  have h₁ := one_pos.trans_le hr
  have h₂ : 0 ≤ Scale.inner δ E k r := by unfold Scale.inner; positivity
  have h₃ : 0 < signal δ E k := one_pos.trans_le (hk.unit hE)
  have h₄ := hk.decay.1
  refine (h.middle hR ht hd hg hm).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hC.plain h₂))
  rw [add_mul]
  refine add_le_add ?_ ?_
  · exact le_trans (le_of_eq (by unfold residual; ring))
      (mul_le_mul (le_abs_self _) (hk.inside hr ht) (by positivity) (abs_nonneg _))
  exact le_trans (le_of_eq (by unfold direct; ring))
    (mul_le_mul (le_abs_self _) (hk.plain hE hr ht) (by positivity) (abs_nonneg _))

end Zone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee
end
