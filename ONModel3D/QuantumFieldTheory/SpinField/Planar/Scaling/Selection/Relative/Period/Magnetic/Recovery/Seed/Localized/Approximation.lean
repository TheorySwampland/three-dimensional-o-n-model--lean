module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Column
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The finite localized table has the same exterior limit as the original centered column, before replacing the far magnetic letters. Projecting afterward retains all orders of the measured jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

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

open Selection.Return.Local.Response (Moves weigh lower)
open Selection.Return.Local.Pair (jetRead)
open Band (Spectrum)

variable (w : Neutral s) {n N : ℕ}
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)


open Letter.Period.Magnetic.Short (Cloud region origin snap)
open Product (joint)
open Smooth (Available Label batch sites kernel)
open Selection.Return.Local.Response (Settles)
open Letter.Packet.Field.Low (Outer)
local notation "b" => (width m : ℝ)
variable {a M} {q : ℕ} {V : Spectrum s 3} {x : Cloud q}
    {he : Outer v} {z : Level s he 3} (p : Projection z)

variable {t : MvPowerSeries (Fin r) ℝ}

variable (a M t)

def mixed (x : Cloud q) (f : Fin q → Test) (z : Test) (d : ℕ) :=
  (price a M t q)^d * Product.joint a M (Fin.cons z f : Fin (q+1) → Test)
    (sites (snap m d (origin x)))

theorem mixed_sub (x : Cloud q) (f : Fin q → Test) (y z : Test) (d : ℕ) :
    mixed a M t x f (y-z) d = mixed a M t x f y d - mixed a M t x f z d := by
  simp only [mixed,Smooth.joint_slot,map_sub,mul_sub]

variable {a M t}

theorem selected_center (ha : Available s) (ht : constantCoeff t = b^(-Δ)) (hd : Δ ≤ 3)
    {H : Fin r → Test} (hH : Chosen a M V w N H) (hx : Function.Injective (origin x))
    {f : Fin q → Test} (hf : ∀ i, V.Above a M Δ (f i)) (L : Fin r → Dual ℝ B) :
    Tendsto (fun d => (∑ j, L j (mixed a M t x f (H j) d)) -
      ∑ j, L j (mixed a M t x f (w.centered j) d)) atTop (𝓝 0) := by
  have hh := tendsto_finsetSum univ fun j _ =>
    center_drop ha ht hd hx f hf _ (hH.error j) (L j)
  simp only [map_zero,sum_const_zero] at hh
  refine hh.congr fun d => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => (congrArg (L i) (mixed_sub a M t x f (H i) (w.centered i) d)).trans
    (map_sub _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
