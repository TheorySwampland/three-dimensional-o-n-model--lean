module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Scalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use one fixed bound for the unsmoothed charge, the direct point and the
two replacement errors. None of these constants depends on a lattice scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Rate Pricing Edge cut cut_zero cut_mem cut_one)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Transport
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Source.Representation
open Source.Expansion (Schedule affine Series actual corrected)
open Source.Insertion (cov)
open Source.Lattice (siteAt)

variable {q t l a d u H L E J N : ℝ} {x : Point 2} {g ω : Point 2 → ℝ}
    {Y Z : Observable} {j : Site}

variable {G : Rig F.ν}
open Equator.Quiet.Profile.Insertion
open Source.Expansion (counter_le counter_nonneg)
open Source.Cloud (cov_smul cov_sub)

structure Tariff (G : Rig ν) (K : ℝ) : Prop where
  unit : 1 ≤ K
  field : G.field ≤ K
  scalar : scalarFee G ≤ K
  spin : Wall.pointFee G.V.P G.probe ≤ K
  bare : Wall.spinFee G.V.P G.probe ≤ K
  pole : G.V.P.A * Wall.magnetic G.V.T ≤ K
  radius : G.V.high ≤ K
  change : G.V.fee ≤ K
  pack : G.pack ≤ K
  pair : G.V.N ≤ K
  slope : G.slope ≤ K
  shift : G.V.D ≤ K
  source : G.B ≤ K
  margin : G.V.T.margin ≤ K

theorem tariff (G : Rig ν) : ∃ K, Tariff G K := by
  have hi : ∀ᶠ K in atTop, Tariff G K := by
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop G.field,
      eventually_ge_atTop (scalarFee G),eventually_ge_atTop (Wall.pointFee G.V.P G.probe),
      eventually_ge_atTop (Wall.spinFee G.V.P G.probe),
      eventually_ge_atTop (G.V.P.A * Wall.magnetic G.V.T),
      eventually_ge_atTop G.V.high,eventually_ge_atTop G.V.fee,
      eventually_ge_atTop G.pack,eventually_ge_atTop G.V.N,eventually_ge_atTop G.slope,
      eventually_ge_atTop G.V.D,eventually_ge_atTop G.B,eventually_ge_atTop G.V.T.margin]
      with K a b c d e h i j k l n o p q
    exact ⟨a,b,c,d,e,h,i,j,k,l,n,o,p,q⟩
  exact hi.exists

theorem Tariff.pos (h : Tariff G K) : 0 < K := zero_lt_one.trans_le h.unit

def reading (F : Frame) (w : Window) (a : ℝ) (x : Point 2) (f : Point 2 → ℝ) :=
  cov F f (actual F a w.u 0 0 f) (F.point x)

namespace Pair

variable (h : Pair F w G a q t b d x) (hk : Tariff G K)
include h hk

theorem left (hf : Local G f) :
    Paid (F.region 0 d) (F.site f) (actual F a w.u 0 0 f)
      (K * b^(-(25/8:ℝ))) :=
  (h.scalar hf).mono (mul_le_mul_of_nonneg_right hk.scalar (rpow_nonneg h.pos.le _))

theorem right (hf : Local G f) :
    Paid (F.region (siteAt F x) d) (F.site f) (F.point x)
      (K * b^(-(3/4:ℝ))) :=
  (h.point hf.source x).mono (mul_le_mul hk.spin
    (rpow_le_rpow_of_nonpos h.pos h.le (by norm_num))
    (rpow_nonneg (h.pos.le.trans h.le) _) hk.pos.le)

theorem zero (hf : Local G f) :
    Paid (F.region 0 d) (F.site f) (F.point 0)
      (K * b^(-(3/4:ℝ))) :=
  (h.origin hf.source).mono (mul_le_mul hk.spin
    (rpow_le_rpow_of_nonpos h.pos h.le (by norm_num))
    (rpow_nonneg (h.pos.le.trans h.le) _) hk.pos.le)

theorem bound (hf : Local G f) : |reading F w a x f| ≤ K^3*b^(-(31/8:ℝ)) := by
  have hp := h.pos
  have hK := hk.pos
  refine ((h.pairing hf.source).cov (h.left hk hf) (h.right hk hf)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk.pair
    (by positivity : 0 ≤ K * b^(-(25/8:ℝ)))) (by positivity : 0 ≤ K * b^(-(3/4:ℝ)))).trans_eq ?_
  rw [show -(31/8:ℝ) = -(25/8:ℝ) + -(3/4:ℝ) by norm_num,rpow_add hp]
  ring

end Pair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
