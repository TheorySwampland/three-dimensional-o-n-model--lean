module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Output

/-! The common pair of magnetic labels controls every ordinary odd
cluster at the fixed lattice radix, uniformly in the outer word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin

open Critical hiding halfTurn
open Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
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

variable {q : ℕ} {T : ℝ}

open Stress.Fusion.Odd (Full)
open Equator.Rigid (normalizedKernel)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open Recovery.Letter.Restart.Symmetry (Group3)
open Band (EnergyIndex energyReadings cut)
open Smooth (turn turnMatrix turn_entry)

variable (V : Spectrum s 3) (p : Seed v) {α e : ℝ}

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "I" => EnergyIndex v 3 e
local notation "D" => EnergyIndex v 3 Δ
local notation "K" => normalizedKernel Q

structure Prepared (t : R) (α : ℝ) : Prop where
  lower : Δ ≤ α
  upper : α ≤ 3
  full : Full K Δ
  gap : cut Q Δ α ≤ cut Q Δ Δ
  available : Available s
  base : constantCoeff t = b^(-Δ)
  step : ∀ n k, transfer a n V Δ (vector a n V p k) = (a.eval n t) • vector a n V p k

theorem prepare (h : Available s) (hf : Full K Δ) (hg : cut Q Δ α ≤ cut Q Δ Δ)
    (hd : Δ ≤ α) (hu : α ≤ 3) : ∃ t : R, Prepared a V p t α := by
  obtain ⟨t,ht,he⟩ := scalar a V p hf hg hd hu
  exact ⟨t,hd,hu,hf,hg,h,ht,he⟩

variable {a V p} {t : MvPowerSeries (Fin r) ℝ} (h : Prepared a V p t α)
include h

theorem Prepared.principal (k : Fin q → Fin 2) (hq : Odd q)
    {x : Cloud q} (hx : Function.Injective x) :
    ∃ c, Principal a M V (label V p ∘ k) (label V p) x (a.eval M t) α c := by
  have h₃ := h.lower.trans h.upper
  have ht (j) := advances a M V p h.available h₃ (a.eval M t) j (h.step M j)
  obtain ⟨c,hc⟩ := main_span a M V p h.full h.gap h.lower h.upper
    (output_odd a M V p h.available h₃ h₃ k hq hx)
  refine ⟨c,h.lower,h.upper,fun i => ht (k i),fun _ => rfl,ht,?_,?_⟩
  · intro i
    simp only [column_label]
    exact hc i
  intro e he hn i
  exact congrFun (other_zero a M V h.full h.gap he hn
    (output_odd a M V p h.available h₃ (he.trans h.upper) k hq hx)) i

theorem Prepared.leading (hd : 0 < Δ) (χ : ℝ → B) (h₀ : χ 1 = 1)
    (hχ : ∀ n : ℕ, ∀ x > (0:ℝ), χ ((b⁻¹)^n*x) = a.eval M t ^ n * χ x) :
    Leading (moment a M (label V p) χ) (radix m) (b^α) (a.eval M t) := by
  refine endpoint a M (V := V) h.available hd ?_ h₀ hχ (fun w _ hi ho => ?_)
  · rw [Pair.residue_eval,h.base]
  exact h.principal M (fun i => (w.2 i).pin.2.2) ho hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin
end
