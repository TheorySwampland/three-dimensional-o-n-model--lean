module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The balanced velocity eliminates the nilpotent transport at the distinguished slot, leaving exactly the cubic power of the block scale. -/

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

variable {ψ u}

theorem centered_limit (ha : Available s) (hu : Moves a M w ψ u) (P : Fin q → Label s)
    (hx : Function.Injective (origin x)) (L : Dual ℝ (Jet ℂ n)) :
    Tendsto (fun d => (b^3)^d * ∑ j, weigh a M (lower a M ψ) L (u j)
        (Product.joint a M (Fin.cons (w.centered j) (batch P d) : Fin (q+1) → Test)
          (sites (snap m d (origin x))))) atTop
      (𝓝 (L (∑ j, u j * jetRead a M (lower a M ψ)
        (kernel a M (Fin.cons (Smooth.neutral p w j) P) (region (origin x)))))) := by
  rw [map_sum]
  have hh := tendsto_finsetSum (univ : Finset (Fin r)) fun j _ =>
    insertion_settles a M w p ha P j hx (weigh a M (lower a M ψ) L (u j))
  refine hh.congr fun d => ?_
  simp only [Smooth.joint_slot]
  exact Response.balanced_insertion (hu.balanced L) d
    (Smooth.slotRead s (batch P d) (sites (snap m d (origin x))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
