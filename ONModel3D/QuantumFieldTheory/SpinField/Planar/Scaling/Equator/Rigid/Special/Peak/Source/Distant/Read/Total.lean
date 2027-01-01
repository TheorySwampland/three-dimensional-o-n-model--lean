module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Read.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Sum.Geometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each nonzero term selects one physical view with its true radial
distance. Sum the distant powers before sending the spatial
cutoff to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

variable {H M' d m r b k σ : ℝ} {z : Site}

variable {S : Shell F.ν A G} {q p D l U X α e : ℝ} {ω' : Point 2 → ℝ}
open Scale (signal)

variable {R T N n P Z J E V : ℝ}

variable {C φ η : ℝ} {mode : Endpoint.Mode}
open Source.Distant (proximity)
open Scale (thin)

open Source.Insertion (coefficient)
open Source.Distant (bulk bulk_pos)
open Equator.Quiet.Profile.Insertion (cut_mem cut_zero)
variable {j : Site → ℝ} {i : Fin 3}

open Source.Distant (capacity capacity_pos center_price proximity_price exterior_sum)
open Equator.Quiet.Profile.Insertion (dyadicCost dyadicCost_ge)
open scoped Classical

def radius (ρ L : ℝ) (x c : Point 2) := ρ⁻¹*depth x*L*depth c

theorem radius_le (hr : ρ ∈ Ioc (0:ℝ) 1) (hl : 1 ≤ L) :
    ρ⁻¹ ≤ radius ρ L x c ∧ depth x*L*depth c ≤ radius ρ L x c ∧
      L*depth c ≤ radius ρ L x c := by
  have ha := one_pos.trans_le hl
  have hx := depth_one x
  have hc := depth_one c
  have hp := inv_pos.mpr hr.1
  have ht := (one_le_inv₀ hr.1).mpr hr.2
  unfold radius
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc,mul_assoc]
    exact le_mul_of_one_le_right hp.le
      (one_le_mul_of_one_le_of_one_le hx (one_le_mul_of_one_le_of_one_le hl hc))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (depth_pos _).le ht) ha.le) (depth_pos _).le
  · rw [mul_assoc _ L]
    exact le_mul_of_one_le_left (mul_pos ha (depth_pos _)).le
      (one_le_mul_of_one_le_of_one_le ht hx)

def longCost (C δ : ℝ) := C * capacity * 8 * dyadicCost δ

def testCost (C N δ : ℝ) := C * (4*N)^(3/2:ℝ) * (2*capacity) * 8 * dyadicCost δ

variable (v : Physical F S w M a q p D l b U δ K ρ L m c x ω g ω' t)
    (h : Setup F.ν S b U K D δ φ N V T Z C) (ht : N ≤ exp F.t)
    (hc : L*depth c ≤ P)
include v h ht hc

theorem view (he : term F w a (total F w ω g t) ω' j i mode z ≠ 0)
    (hk : Z^(δ⁻¹)*P^(order δ) ≤ ‖F.position z‖) :
    View F S w M a q p D l b U δ K ρ L m c x ω g ω' t φ N V T Z C z ‖F.position z‖ P := by
  have hx := depth_one c
  have hl := v.range.size
  have hp := (one_le_mul_of_one_le_of_one_le hl hx).trans hc
  exact ⟨v,h,ht,room h.threshold h.small hp hk,
    (le_mul_of_one_le_left (depth_pos _).le hl).trans hc,
    (le_mul_of_one_le_right (zero_le_one.trans hl) hx).trans hc,rfl,
    (support (zero_lt_one.trans_le (v.frame.test.trans v.frame.edge)) he).2⟩

theorem sum_long (hp : ρ⁻¹ ≤ P) (hx : depth x*L*depth c ≤ P)
    (hr : Z^(δ⁻¹)*P^(order δ) ≤ R) (hj : Endpoint.Bound F mode j)
    (hs : ∀ z, j z ≠ 0 → R ≤ ‖F.position z‖) (i : Fin 3) :
    |Endpoint.read F w a (total F w ω g t) ω' j i mode| ≤ longCost C δ * R^(-δ) := by
  let f := term F w a (total F w ω g t) ω' j i mode
  have hu := (one_le_inv₀ v.range.unit.1).mpr v.range.unit.2
  have hR := (room h.threshold h.small (hu.trans hp) hr).magnitude
  have he (z) (hz : f z ≠ 0) : R ≤ ‖F.position z‖ :=
    hs z (support (zero_lt_one.trans_le (v.frame.test.trans v.frame.edge)) hz).1
  change |∑ z ∈ box (F.extent w.L), f z| ≤ _
  rw [← Finset.sum_filter_ne_zero]
  refine exterior_sum (center_price (v.frame.depth.trans v.frame.time)) capacity_pos.le
    (zero_le_one.trans h.budget.high) h.small.1 ?_ hR ?_
  · intro z hz
    have hi := (Finset.mem_filter.mp hz).2
    exact (view v h ht hc hi (hr.trans (he z hi))).long_term hx hp hj i
  intro z hz
  exact he z (Finset.mem_filter.mp hz).2

omit hc in
theorem sum_test (hg : Test 1 x g) (hj : ∀ z, |j z| ≤ 1)
    (hs : ∀ z, j z ≠ 0 → Z^(δ⁻¹)*(L*depth c)^(order δ) ≤ ‖F.position z‖) (i : Fin 3) :
    |Endpoint.read F w a (total F w ω g t) ω' j i (false,false)| ≤
      testCost C N δ * ρ^(-(1/100:ℝ)) * depth x^(3/2:ℝ) := by
  let f := term F w a (total F w ω g t) ω' j i (false,false)
  have he (z) (hz : f z ≠ 0) : Z^(δ⁻¹)*(L*depth c)^(order δ) ≤ ‖F.position z‖ :=
    hs z (support (zero_lt_one.trans_le (v.frame.test.trans v.frame.edge)) hz).1
  have hC := overall_pos h.budget.high h.floor v.range.unit.1 (depth_one x)
  have hb := capacity_pos
  change |∑ z ∈ box (F.extent w.L), f z| ≤ _
  rw [← Finset.sum_filter_ne_zero]
  refine (exterior_sum (proximity_price (v.frame.depth.trans v.frame.time) x)
    (by positivity) hC.le h.small.1 ?_ le_rfl ?_).trans_eq ?_
  · intro z hz
    have hi := (Finset.mem_filter.mp hz).2
    exact (view v h ht le_rfl hi (he z hi)).outer_term hg hj i
  · intro z hz
    have hi := (Finset.mem_filter.mp hz).2
    exact le_min (view v h ht le_rfl hi (he z hi)).room.magnitude
      (le_add_of_nonneg_right dist_nonneg)
  rw [one_rpow]
  unfold overall testCost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field
end
