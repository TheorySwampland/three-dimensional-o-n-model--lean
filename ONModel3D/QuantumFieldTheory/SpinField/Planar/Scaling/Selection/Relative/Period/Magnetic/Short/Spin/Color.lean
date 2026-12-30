module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Action
import Mathlib.Tactic.FinCases

/-! The sign and exchange identities imply the full signed permutation law. -/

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

open Recovery.Letter.Restart.Symmetry (Signed)
local notation "U" => v.U.onTest v.fixed

private theorem diagonal (f : Fin 2 → Bool) (k : Fin 2) :
    U (1,⟨1,f⟩) (p.test k) = (if f k then (-1:ℝ) else 1) • p.test k := by
  have he (g : Group3) (h₁ : g.1 = 1) (hp : g.2.perm = 1)
      (h₀ : f 0 = g.2.flip 0) (h₂ : f 1 = g.2.flip 1) :
      ((1,⟨1,f⟩) : Group3) = g := by
    refine Prod.ext h₁.symm (Signed.ext hp.symm ?_)
    intro i
    fin_cases i
    · exact h₀
    exact h₂
  have hn (i : Fin 2) : (-1:ℝ) • p.test i = -p.test i := neg_one_smul ℝ (p.test i)
  cases h₀ : f 0 <;> cases h₁ : f 1
  · rw [he 1 rfl rfl h₀ h₁,v.U.onTest_one]
    fin_cases k <;> simp [h₀,h₁]
  · rw [he (halfTurn * reflect) rfl rfl h₀ h₁,v.U.onTest_mul]
    fin_cases k <;> simp [h₀,h₁,p.negative,p.positive,p.odd_test,hn]
  · rw [he reflect rfl rfl h₀ h₁]
    fin_cases k <;> simp [h₀,h₁,p.negative,p.positive,hn]
  · rw [he halfTurn rfl rfl h₀ h₁,p.odd_test]
    fin_cases k <;> simp [h₀,h₁,hn]

theorem Seed.signed (g : Signed (Fin 2)) (k : Fin 2) :
    U (1,g) (p.test k) = g.sign k • p.test (g.perm k) := by
  have hp : g.perm 0 ≠ g.perm 1 := g.perm.injective.ne (by decide)
  have he : g.perm = 1 ∨ g.perm = Equiv.swap 0 1 := by
    by_cases h : g.perm 0 = 0
    · left
      have h' : g.perm 1 = 1 := by omega
      exact Equiv.ext fun i => by fin_cases i; exact h; exact h'
    right
    have h₁ : g.perm 0 = 1 := by omega
    have h₀ : g.perm 1 = 0 := by omega
    exact Equiv.ext fun i => by fin_cases i; exact h₁; exact h₀
  rcases he with he|he
  · have he' : g = ⟨1,g.flip⟩ := Signed.ext he (fun _ => rfl)
    rw [he',diagonal]
    rfl
  have ht : ((1,g) : Group3) = exchange * (1,⟨1,g.flip⟩) := by
    refine Prod.ext rfl (Signed.ext ?_ (fun i => (Bool.xor_false _).symm))
    change g.perm = Equiv.swap 0 1 * 1
    rw [mul_one,he]
  rw [ht,v.U.onTest_mul,diagonal,map_smul,he,Signed.sign]
  fin_cases k <;> simp [p.first,p.second]

theorem rotate_signed (hd : Δ ≤ 3) (g : Signed (Fin 2)) (k : Fin 2) :
    (rotate a M V Δ (1,g)).mulVec (vector a M V p k) =
      algebraMap ℝ B (g.sign k) • vector a M V p (g.perm k) := by
  have hs (c : ℝ) (x : regular v.fixed) : embed (c • x) = (C c : R) • (embed x : Test) := by
    apply Series.ext
    intro d
    rw [term_C,term_embed,term_embed]
    split <;> simp
  rw [rotate_vector a M V p hd,p.signed,hs]
  funext i
  rw [coord,Band.Spectrum.entry,map_smul,smul_eq_mul,map_mul,c_eq_algebraMap,AlgHom.commutes]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin
end
