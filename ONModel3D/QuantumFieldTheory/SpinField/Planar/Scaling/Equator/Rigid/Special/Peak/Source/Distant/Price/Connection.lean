module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Bilinear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Unit.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare a connected pair to its distant mask without taking
absolute values of the two local scalar counterterms separately. -/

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

open Source.Insertion (cov cov_comm)


variable {I J W : Stress.Fixed.Observable} {N V : ℝ}

theorem triangle (h : F.Pairing f z b b D)
    (hi : Paid (F.region 0 b) (F.site f) I K)
    (hj : Paid (F.region z b) (F.site f) J H)
    (hw : Paid (F.region z b) (F.site f) (W - J) U)
    (hb : |cov F f I J| ≤ V) :
    |cov F f I W| ≤ D*K*U + V := by
  have he := hw.apply hj
  have hc : |cov F f I (W-J)| ≤ D*K*U := h.cov hi hw
  rw [cov_comm,Source.Cloud.cov_sub (Frame.covered_weight h.smooth h.compact)
    he.bounded hj.bounded hi.bounded,cov_comm _ _ W,cov_comm _ _ J] at hc
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans hc)).trans
    (add_le_add le_rfl hb)

theorem pair (h : Packet F S w M a q p D l) (hf : PositiveSource f A)
    (ht : (S.N:ℝ) ≤ exp F.t) (hr : 10^8 ≤ r) (hz : r ≤ ‖F.position z‖) :
    F.Pairing f z (r/10^7) (r/10^7) S.D := by
  obtain ⟨_,hp,_⟩ := h.common
  have h₁ : 1 ≤ r/10^7 := by linarith only [hr]
  have h₂ := le_mul_of_one_le_left (exp_pos F.t).le h₁
  exact Frame.pairing S.P.free hp.ready.smooth hf.toCompactSource hf.nonneg S.separate
    (ht.trans h₂) ((one_le_exp hp.ready.time).trans h₂) (by linarith only [hz])

theorem value (h : F.Pairing f z (r/10^7) (r/10^7) D) (hr : 10^8 ≤ r)
    (hi : Charged F f z I K X)
    (hj : Paid (F.region z (r/10^7)) (F.site f) J H) :
    |cov F f I J| ≤ D*K*H :=
  h.cov (hi.here.extend (F.region_mono 0 (by linarith only [hr]))) hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee
end
