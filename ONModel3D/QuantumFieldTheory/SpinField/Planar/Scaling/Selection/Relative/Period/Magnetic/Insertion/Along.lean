module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Frame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Restrict an order M + 1 moving insertion to the stationary quotient of order M. A common series for the separated kernel identifies its two readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion

open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed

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




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff separation radialCut radialCut_cutoff)
open UniqueCFT.Rigidity.Ward (WardLaw pairAt logRadius)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}


open UniqueCFT.Rigidity
local notation "Y" => labels p w (label V f)

open Letter.Period.Magnetic.Short (Cloud origin region locations)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Germ (specialize)
open Letter.Period.Separated (along)
open Network.Flow (Family)
open Network.Flow.Mark (Exterior)
open scoped Matrix

variable (U : Fields a α) (hn : n ≤ M)
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    (heq : ∀ f, specialize φ f = Jet.project n (specialize ψ f))
local notation "Q₀" => Letter.Period.Separated.Quotient a.drift M
local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "ρ₀" => along hn φ
local notation "Φ" => Pair.jetRead a (M+1) (lower a (M+1) ψ)
local notation "E₀" => Short.Cubic.embedding (J := Q₀) M U π₀ w
local notation "E₁" => Short.Cubic.embedding (M+1) U Φ w
local notation "I₃" => Band.EnergyIndex v 3 3

include heq

theorem along_eval (f : R) : ρ₀ (π₀ (a.eval M f)) = Φ (a.eval (M+1) f) := by
  rw [StationaryCoordinates.eval,Letter.Period.atRoot_apply,StationaryCoordinates.eval,
    Letter.Period.atRoot_apply]
  exact heq _

include U in
theorem along_kernel (P : Fin q → Label s) {x : Cloud q} (hx : Function.Injective x) :
    ρ₀ (π₀ (Smooth.kernel a M P (region x))) = Φ (Smooth.kernel a (M+1) P (region x)) := by
  obtain ⟨f,hf⟩ := Short.kernel_series a U.prepared.available P hx
  rw [← hf,← hf]
  exact along_eval hn heq f

theorem along_embedding (i : I₃) (j : Fin r) :
    ρ₀ (E₀ i j) = E₁ i j := along_eval hn heq _

theorem along_row {O : Family} (ho : Exterior O) (i : I₃) :
    ρ₀ (Short.Cubic.row (J := Q₀) M U π₀ O i) = Short.Cubic.row (M+1) U Φ O i := by
  have hx : Function.Injective (origin (locations O)) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨j,hj⟩ => ho.2.2 j hj,ho.2.1⟩
  simp only [Short.Cubic.row,Short.Cubic.factor,Short.units,Fields.norm,Fields.charge,
    map_mul,map_pow,map_prod,along_eval hn heq,along_kernel U hn heq _ hx]

theorem along_fixed {u : Fin r → Jet ℂ n} (hu : Moves a (M+1) w ψ u) :
    ((ρ₀).mapMatrix (1 + a.measured M w.increment)) *ᵥ u = u := by
  have h : 1 + a.measured M w.increment = a.measured M (1+w.increment) := by
    ext i j
    change (1 : Matrix _ _ Q₀) i j + π₀ (a.eval M (w.increment i j)) = π₀ (a.eval M ((1 + w.increment) i j))
    rw [Matrix.add_apply,Matrix.one_apply,Matrix.one_apply,map_add,map_add]
    split <;> simp only [map_zero,map_one]
  rw [h]
  funext i
  refine Eq.trans ?_ (velocity_block hu i)
  change (∑ j, ρ₀ (π₀ (a.eval M ((1 + w.increment) i j))) * u j) = _
  exact sum_congr rfl fun j _ => congrArg (· * u j) (along_eval hn heq ((1 + w.increment) i j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
