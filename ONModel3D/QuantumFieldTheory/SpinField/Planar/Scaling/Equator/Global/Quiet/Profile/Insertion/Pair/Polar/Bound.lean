module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Polar.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Polar.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Polar.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The actual primitive trajectory controls the signed first
moment all the way to the macroscopic source wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Price (Paid)
open Rigid.Special.Source.Insertion (mean_sub mean_smul mass_pos)

open Critical NonGaussian Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter (Scalar m)

variable {F : Frame} {B r w d u v K J T : ℝ} {P : Pricing F.ν B}
    {g : Primitive.Control} {Y : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)}
    {f ω : Point 2 → ℝ} {W : Site → ℝ}

theorem Ready.polar (h : F.Ready P w) (hν : IsFreeBoundaryState betaChi F.ν)
    (hf : PositiveSource f B) (hr : 128 ≤ r*exp F.t) (hw : 8192*(2:ℝ)*r ≤ w)
    (hwd : w ≤ d) (hd : 8*d ≤ 1)
    (hx : IsBoundedObservable F.A) (hs : DependsOn F.A (box (Count.inner (exp F.t) r) : Set Site))
    (ha : Scalar F.A) (hW : F.Radial r W)
    (hg : Primitive.Access g F.ν Y O T)
    (hT : T ≤ log (2*((4096*Count.inner (exp F.t) r:ℕ):ℝ)))
    (hY : ∀ x ∈ Icc (log (2*((4096*Count.inner (exp F.t) r:ℕ):ℝ)))
      (log (Count.inner (exp F.t) d)), Y x ∈ O)
    (hK : 0 ≤ K)
    (hm : let n := Count.inner (exp F.t) r
      m (2*((4096*n:ℕ):ℝ)) (F.vectorLayer n W) ≤ K)
    (hJ : 0 ≤ J)
    (hj : ∀ z, ‖F.position z‖ ∈ Icc r (2*r) →
      |F.pair u v z f ω - F.mean f (F.mask w 0 f (F.interaction z))| ≤ J) (i : Fin 3) :
    let n := Count.inner (exp F.t) r
    |∑ z ∈ Count.annulus n, F.ringMoment W i z * F.pair u v z f ω| ≤
      2*Count.volumeCost*r^4*J +
      (P.A + transferCost P.A P.C (2+g.c)) * (g.polarCost * (8192*r/d)^(2+g.c) * K) := by
  intro n
  have hr' : 0 < r := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hr) (exp_pos _).le
  have hn : 1 ≤ n := (Count.inner_bounds hr).1
  have hn' : 0 < 4096*n := by omega
  have hp := hW.polar ha n
  have hv := vectorLayer_reading hν hn hx hs hp
  have hs' := (hv i).support
  rw [Nat.floor_natCast] at hs'
  have h₁ := hW.approximation hr' hr h.smooth hf hx hJ hj i
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h₁)).trans
    (add_le_add le_rfl ?_)
  have hw' : 8192*((2:ℕ):ℝ)*r ≤ w := by simpa using hw
  have he : 2+g.c ∈ Ico (0:ℝ) (9/4) := ⟨by linarith only [g.polar_power.1],g.polar_power.2⟩
  refine h.wall_transfer hν hf hr (by decide : 1 ≤ (2:ℕ)) hw' hwd hd he
    g.polarCost_pos.le hK (hv i).bounded hs' ?_
  intro t ht m' L hL
  have hl : 0 < L := lt_of_lt_of_le (by change 0 < 2*(4096*n); omega) hL
  have hb : log L ≤ log (Count.inner (exp F.t) d) :=
    log_le_log (by positivity) (Nat.cast_le.mpr (inner_mono F.t ht.2))
  exact (hg.polar_wall hn' hL hT (fun x hx => hY x ⟨hx.1,hx.2.trans hb⟩) hv hp i).trans
    (mul_le_mul_of_nonneg_left hm (mul_nonneg g.polarCost_pos.le (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
