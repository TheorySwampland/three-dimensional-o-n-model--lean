module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Probe

/-! The neutral velocity gives a strictly stationary reading of the block sum, approached by a fixed finite cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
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

open Selection.Return.Local.Response (Moves weigh lower Balanced block_reading blockInput)
open Selection.Return.Local.Pair (raw)
open Band (Spectrum)

variable (w : Neutral s) (W : Fin r → Dual ℝ (QuotientRing (Fin r) a.drift M))

theorem stationary (hW : Selection.Return.Local.Response.Balanced a M w W) (J : Test →ₗ[R] R) (n : ℕ) :
    ∑ j, W j (a.eval M (J ((whole s ^ n) (w.centered j)))) =
      ∑ j, W j (a.eval M (J (w.centered j))) := by
  induction n generalizing J with
  | zero => rfl
  | succ n ih =>
    have he (i) : a.eval M (J (whole s (w.centered i))) =
        ∑ k, a.eval M (Selection.Return.Local.Response.blockEntry w k i) *
          a.eval M (J (w.centered k)) := by
      rw [whole_sum,map_sum,map_sum]
      exact block_reading a M w J i
    simp only [pow_succ',mul_apply_eq_comp]
    rw [show (∑ j, W j (a.eval M (J (whole s ((whole s ^ n) (w.centered j)))))) =
        ∑ j, W j (a.eval M (J (whole s (w.centered j)))) from ih (J.comp (whole s))]
    simp only [he,map_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => hW k _

variable {N n : ℕ} {V : Spectrum s 3} {H : Fin r → Series (Fin r) (regular v.fixed)}

def coarse (H : Fin r → Test) (t : Letter.Pattern A) (y : Site) (d : ℕ) :=
  ∑ j, W j (a.eval M (raw s y (embed (event v t)) ((whole s ^ d) (H j))))

theorem coarse_limit (hc : Chosen a M V w N H) (hW : Selection.Return.Local.Response.Balanced a M w W)
    (t : Letter.Pattern A) (y : Site) :
    Tendsto (coarse a M W H t y) atTop
      (𝓝 (∑ j, W j (a.eval M (raw s y (embed (event v t)) (w.centered j))))) := by
  let J := raw s y (embed (event v t))
  have hi (j : Fin r) : Invariant (H j - w.centered j) :=
    fun g => by rw [map_sub,hc.fixed j g,Smooth.turn_centered]
  have hd : Summable fun d : ℕ =>
      ∑ j, W j (a.eval M (J ((whole s ^ d) (H j - w.centered j)))) :=
    summable_sum fun j _ => tested a M (event v t) y (W j)
      (fun L => discard a M (hi j) (hc.error j) L)
  have ht := hd.tendsto_atTop_zero
  have he (d : ℕ) :
      (∑ j, W j (a.eval M (J ((whole s ^ d) (H j - w.centered j))))) =
        coarse a M W H t y d - ∑ j, W j (a.eval M (J (w.centered j))) := by
    simp only [map_sub,sum_sub_distrib]
    rw [stationary a M w W hW J d]
    rfl
  simp_rw [he] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [norm_zero] using ht.norm

theorem weighted {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {u : Fin r → Jet ℂ n} (hu : Moves a M w ψ u) (hc : Chosen a M V w N H)
    (L : Dual ℝ (Jet ℂ n)) (t : Letter.Pattern A) (y : Site) :
    Tendsto (coarse a M (fun i => weigh a M (lower a M ψ) L (u i)) H t y)
      atTop (𝓝 (contribution a M w ψ u L t y)) :=
  coarse_limit a M w _ hc (hu.balanced L) t y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
