module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Arc
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert.Response

/-! The derivative of the stationary law along an arc is the total insertion of the
centered neutral tests, weighted by the velocity of the arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Letter.Period (packetResponse seriesPartial)
open Letter.Period.Separated (along)
open UniqueCFT.Rigidity.Arc (RealJet realForm)
open Smooth (Available)
open Pair (raw)
open Speed.Depth.Radial.Magnetic (Insert.green Insert.greenConstant Insert.green_poisson
  Insert.response Insert.response_euler)
open NonGaussian (betaChi)
open Measured (euler)
open Letter.Packet.Field.Low (Outer)

variable (w : Letter.Period.Neutral s) {n : ℕ} (hn : n ≤ M)
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    {ν : Collision.State} {S₀ : LatticeFamily} {p : RealTest}

theorem velocity_fixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ p) (he : Outer v) (k : Fin r) :
    ∑ i, a.arcRead ψ (blockEntry w k i) * a.arcVelocity hn ψ i = a.arcVelocity hn ψ k := by
  let f := (along hn ψ).mapMatrix (m := Fin r)
  let N := a.measured M w.increment
  have hz : (f N).mulVec (a.arcVelocity hn ψ) = 0 := by
    change (f N).mulVec ((f (a.marker M)).mulVec (Letter.Period.Separated.speed ψ)) = 0
    rw [Matrix.mulVec_mulVec,← f.map_mul,← w.period a M hν hS hp hQ he,f.map_mul,
      ← Matrix.mulVec_mulVec,Letter.Period.Separated.stationary_speed a.experiment.zero hn ψ,
      Matrix.mulVec_zero]
  have hk : ∑ i, a.arcRead ψ (w.increment k i) * a.arcVelocity hn ψ i = 0 := congrFun hz k
  have hs (i : Fin r) : a.arcRead ψ (blockEntry w k i) * a.arcVelocity hn ψ i =
      (if k = i then a.arcVelocity hn ψ i else 0) +
        a.arcRead ψ (w.increment k i) * a.arcVelocity hn ψ i := by
    rw [blockEntry,Matrix.add_apply,map_add,add_mul,Matrix.one_apply]
    congr 1
    split
    · rw [map_one,one_mul]
    · rw [map_zero,zero_mul]
  rw [sum_congr rfl fun i _ => hs i,sum_add_distrib,hk,add_zero,sum_ite_eq,ite_eq_left (mem_univ k)]

/-- A real functional of the arc after multiplication by one coefficient. -/
def weigh (ℓ : Dual ℝ (Jet ℂ n)) (c : Jet ℂ n) : Dual ℝ B :=
  (ℓ.comp (LinearMap.mulLeft ℝ c)).comp (Pair.jetRead a M ψ).toLinearMap

private theorem total_sub (h : Available s) (L : Dual ℝ B) (x y : Test) (i : Fin r) :
    total a M L (x-y) (w.centered i) =
      total a M L x (w.centered i)-total a M L y (w.centered i) := by
  rw [total,total,total,← (centered_summable a M w h L x i).tsum_sub (centered_summable a M w h L y i)]
  exact tsum_congr fun u => by rw [map_sub,LinearMap.sub_apply,map_sub,map_sub]

private theorem total_unit (L : Dual ℝ B) (c : R) (i : Fin r) :
    total a M L (c • (embed (Meet.Restart.Layer.unitTest v.estimates) : Test)) (w.centered i) = 0 := by
  have hz (u : Site) : L (a.eval M (raw s u (c • (embed (Meet.Restart.Layer.unitTest v.estimates) : Test))
      (w.centered i))) = 0 := by
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,map_mul,pair_unit,centered_reading,mul_zero,map_zero]
  rw [total,tsum_congr hz,tsum_zero]

theorem arc_response (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ p) (he : Outer v) (h : Available s)
    (ℓ : Dual ℝ (Jet ℂ n)) (x : Test) :
    HasSum (fun u => ℓ (∑ i, a.arcVelocity hn ψ i * a.arcRead ψ (raw s u x (w.centered i))))
      (ℓ (euler n (a.arcRead ψ (reading s.dynamics.Q x)) -
        ∑ i, a.arcVelocity hn ψ i * a.arcRead ψ (reading s.dynamics.Q (seriesPartial i x)))) := by
  let g := Insert.green s x
  let W (i : Fin r) := weigh a M ψ ℓ (a.arcVelocity hn ψ i)
  have hW (i : Fin r) (q : R) : W i (a.eval M q) = ℓ (a.arcVelocity hn ψ i * a.arcRead ψ q) := rfl
  have hsum := hasSum_sum (s := univ) fun i (_ : i ∈ univ) =>
    (centered_summable a M w h (W i) x i).hasSum
  simp only [hW,← map_sum] at hsum
  convert hsum using 1
  rw [Insert.response_euler s a hn ψ w hν hS hp hQ he x]
  simp only [Insert.response,map_add,mul_add,sum_add_distrib,add_sub_cancel_left]
  rw [map_sum]
  change ∑ i, W i (a.eval M (reading s.dynamics.Q (packetResponse s (w.column i) g))) =
    ∑ i, total a M (W i) x (w.centered i)
  simp only [response_split a M w h,sum_sub_distrib]
  rw [sum_comm (s := univ) (t := univ)]
  have hc (k : Fin r) : ∑ i, total a M ((W i).comp (LinearMap.mulLeft ℝ (a.eval M (blockEntry w k i))))
      (posterior s g) (w.centered k) = total a M (W k) (posterior s g) (w.centered k) := by
    have h₁ := hasSum_sum (s := univ) fun i (_ : i ∈ univ) => (centered_summable a M w h
      ((W i).comp (LinearMap.mulLeft ℝ (a.eval M (blockEntry w k i)))) (posterior s g) k).hasSum
    refine h₁.tsum_eq.symm.trans (tsum_congr fun u => ?_)
    change ∑ i, W i (a.eval M (blockEntry w k i) * a.eval M _) = W k (a.eval M _)
    simp only [← map_mul (a.eval M),hW]
    rw [← map_sum,← velocity_fixed a M w hn ψ hν hS hp hQ he k,sum_mul]
    refine congrArg ℓ (sum_congr rfl fun i _ => ?_)
    rw [map_mul]
    ring
  simp only [hc]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← total_sub a M w h,Insert.green_poisson s x,total_sub a M w h,total_unit,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
