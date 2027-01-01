module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Integral.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Region
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The mark is tested only on cells that can see the source. For a fixed mark
the empty central ball leaves enough space for an intervening screen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

def Active (F : Frame) (f : Point 2 → ℝ) (u : ℝ) (z : Site) : Prop :=
  ∃ x, f x ≠ 0 ∧ dist x (F.position z) ≤ 34*u

structure Observer (F : Frame) (f : Point 2 → ℝ) (X : Observable) (u d K : ℝ) : Prop
    extends Test F f X where
  nonneg : 0 ≤ K
  bound : ∀ z, Active F f u z → ∀ {Y : Observable} {A : ℝ},
    Paid (F.region z d) (F.site f) Y A → |read F f X Y| ≤ K*A

theorem Test.plain (h : Test F f 1) (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : PositiveSource f B) (u d : ℝ) : Observer F f 1 u d 1 := by
  refine ⟨h,zero_le_one,fun z _ Y A hp => ?_⟩
  rw [read,mul_one,one_mul]
  exact Frame.paid_mean hν hρ hf.toCompactSource hf.nonneg hp

theorem Test.marked (h : Test F f X) (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : PositiveSource f B) {n : ℕ} (hs : Shield.Separation K n) (hk : 0 ≤ K)
    (hn : (n:ℝ) ≤ d*exp F.t) (hl : 1 ≤ d*exp F.t)
    (hz : ∀ x, ‖x‖ ≤ 10000000*d + 34*u → f x = 0)
    (hp : Paid (F.region 0 d) (F.site f) X A) :
    Observer F f X u d ((K+1)*A) := by
  refine ⟨h,mul_nonneg (by positivity) hp.nonneg,?_⟩
  rintro z ⟨p,hp',hd⟩ Y L hy
  have he := norm_le_norm_add_norm_sub (F.position z) p
  rw [← dist_eq_norm,dist_comm] at he
  have hm : 10000000*d ≤ ‖F.position z‖ :=
    le_of_not_gt fun ht => hp' (hz p (by linarith only [hd,he,ht]))
  rw [read,mul_comm Y X]
  exact (Frame.pairing hν hρ hf.toCompactSource hf.nonneg hs hn hl hm).joint hp hy

theorem Integral.bound (h : Integral F f X S Y) (hd : 0 ≤ D)
    (hs : ∀ x, D < ‖x‖ → S x = 0) (hb : ∀ x, ‖x‖ ≤ D → |read F f X (S x)| ≤ K) :
    |read F f X Y| ≤ K * (2*D)^3 := by
  have he (x : Point 2) (hx : x ∉ Metric.closedBall (0:Point 2) D) : read F f X (S x) = 0 := by
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
    rw [hs x hx,read_zero]
  rw [← h.eq,← Real.norm_eq_abs,← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  refine (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
    (C := K) ?_).trans_eq ?_
  · intro x hx
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    rw [Real.norm_eq_abs]
    exact hb x hx
  rw [measureReal_def,Real.volume_pi_closedBall _ hd,Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
