module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Outside a large relative length the terminal covariance has a
strictly summable power. The magnetic reading can also carry its
small additional factor of distance. -/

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

open Moment.Scale (signal thin outer inner)
variable {T E C : ℝ}

namespace Zone

variable (h : Zone F S w M a q p D l b U δ f ω z k H (signal δ E k))
    (hd : Dose F f z k (thin δ k) S.σ)
    (hC : Budget S b U H δ T L C)
    (hk : Scale.Range δ k)
    (hE : 1 ≤ E) (hX : 1 ≤ X)
include h hd hC hk hE hX

theorem exterior_magnetic (hm : m.2 = true) :
    Endpoint.factor F m z * |Endpoint.pair F a w.u w.v z f ω m| ≤ C * outer δ E X k := by
  have he := h.magnetic h.radius le_rfl hd hm
  rw [Endpoint.factor,ite_eq_left hm,depth,h.distance]
  have hp := hk.pos
  have h₀ := one_pos.trans_le hE
  have h₁ := one_pos.trans_le hX
  have h₂ : 0 ≤ outer δ E X k := by unfold outer; positivity
  have h₃ : 0 < signal δ E k := one_pos.trans_le (hk.unit hE)
  have h₄ := hk.decay.1
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC.magnetic h₂)
  have hu := mul_le_mul (le_abs_self (weight S b H)) (hk.point hE hX) (by positivity)
    (abs_nonneg _)
  exact le_trans (le_of_eq (by unfold weight; ring)) (hu.trans_eq (by ring))

theorem exterior_scalar (hm : m.2 = false) (hg : G.cost*10^33 ≤ k^δ) (hb : 1 ≤ B)
    (hs : Unit.Sparse B f) (ho : Source.Tail.Outer.Estimate F.ν φ L N)
    (ht : N ≤ exp F.t) (hr : N ≤ k/B) (hB : B ≤ X*k^δ)
    (hφ : 1+100*δ ≤ φ) (hφ' : φ ≤ 9/8) :
    Endpoint.factor F m z * |Endpoint.pair F a w.u w.v z f ω m| ≤ C * outer δ E X k := by
  have hp := hk.pos
  have h₀ := one_pos.trans_le hE
  have h₁ := one_pos.trans_le hX
  have h₂ : 0 ≤ outer δ E X k := by unfold outer; positivity
  have h₃ : 0 < signal δ E k := one_pos.trans_le (hk.unit hE)
  have h₄ := hk.decay.1
  have h₅ := one_pos.trans_le hb
  have ht' := h.far hg hb hs hd hm ho ht hr
  rw [Endpoint.factor,ite_eq_right (by simp [hm]),one_mul]
  refine ht'.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hC.large h₂))
  rw [add_mul]
  refine add_le_add ?_ ?_
  · exact le_trans (le_of_eq (by unfold residual; ring))
      (mul_le_mul (le_abs_self _) (hk.total hX) (by positivity) (abs_nonneg _))
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul (le_abs_self _) (hk.gain hE hX h₅ hB hφ hφ') (by positivity) (abs_nonneg _))

end Zone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee
end
