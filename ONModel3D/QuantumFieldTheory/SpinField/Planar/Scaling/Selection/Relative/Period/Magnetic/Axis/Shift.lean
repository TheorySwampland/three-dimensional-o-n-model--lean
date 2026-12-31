module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Prepared

/-! Shifting the lower cutoff transports a magnetic input by one
scalar and its coefficient derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis

open Critical hiding halfTurn
open Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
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

open UniqueCFT.Rigidity.Profile (Vector Cutoff site)
open Recovery.Letter.Restart.Symmetry (Group3 Signed)
open Letter.Packet.Field.Low (Outer Inner)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open NonGaussian (betaChi)
open Short.Spin (Seed label rotate vector)
open Band (EnergyIndex cut)
open Smooth (turn turnMatrix turn_entry neutral)
open Selection.Return.Local.Response

variable {a M} {n : ℕ} {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {χ : Vector → ℝ} {ρ : ℝ} {e : ℝ}
    (V : Spectrum s 3) (p : Seed v) (hu : Moves a M w ψ u)

local notation "D" => EnergyIndex v 3 Δ
local notation "Φ" => Pair.jetRead a M (lower a M ψ)
local notation "J" => Jet ℂ n

variable {t : MvPowerSeries (Fin r) ℝ} {P : Label s}
    (ha : Short.Advances a M (a.eval M t) P)
    (ht : constantCoeff t ≠ 0)

include ha ht in
theorem input_shift (k d : ℕ) : Short.Scaled a M (a.eval M (t⁻¹ ^ d))
    (P.input (k+d)) (P.input k) := by
  intro H
  induction d with
  | zero => rw [pow_zero,map_one,one_mul,Nat.add_zero]
  | succ d ih =>
    have he := ha (k+d+1) H
    rw [P.advance_input] at he
    rw [pow_succ',map_mul,mul_assoc,← ih,he,← mul_assoc,← map_mul,
      MvPowerSeries.inv_mul_cancel t ht,map_one,one_mul,Nat.add_succ]

include ha in
theorem row_shift (W : Spectrum s T) (i : EnergyIndex v T e) (d : ℕ) :
    ∑ j, rowTransfer (a := a) (M := M) W e d i j * W.entry a M j (P.input 0) =
      (a.eval M t)^d * W.entry a M i (P.input 0) := by
  have h₀ (n : ℕ) : Selection.Return.Local.posterior s (P.input n) = P.advance.input n := by
    rw [← P.advance_input n]
    exact P.advance.frame.normalized_step n _
  have hs : a.eval M (rowAt W i d (P.input 0)) =
      ∑ j, rowTransfer (a := a) (M := M) W e d i j * W.entry a M j (P.input 0) := by
    have he := rowAt_shift (a := a) (M := M) W i 0 d (P.input 0)
    rw [zero_add] at he
    exact he
  rw [← hs]
  clear hs
  induction d with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ d ih =>
    have he := ha 0 (rowAt W i d)
    rw [← h₀] at he
    have hy : rowAt W i (d+1) (P.input 0) =
        rowAt W i d (Selection.Return.Local.posterior s (P.input 0)) := by
      rw [rowAt,rowAt,LinearMap.comp_apply,LinearMap.comp_apply,pow_succ,mul_apply_eq_comp]
    rw [hy,he,ih,pow_succ',mul_assoc]

include hu ha ht

theorem shifted (W : Spectrum s T) (i : EnergyIndex v T e) (hχ : Cutoff χ ρ)
    (k d : ℕ) :
    nearJet a M (lower a M ψ) w u χ k (rowAt W i (k+d)) (P.input (k+d)) =
      ∑ j, Φ (rowTransfer (a := a) (M := M) W e d i j) *
        (Φ (a.eval M (t⁻¹ ^ d)) * nearJet a M (lower a M ψ) w u χ k (rowAt W j k) (P.input k)
          + RealJet.dot n (ψ (a.eval M (t⁻¹ ^ d))) * Φ (W.entry a M j (P.input 0))) := by
  rw [nearJet_reading (lower a M ψ) hχ k (fun j => rowAt W j k)
    (fun j => rowTransfer (a := a) (M := M) W e d i j) (fun x => rowAt_shift W i k d x)]
  refine sum_congr rfl fun j _ => ?_
  rw [near_scalar hu hχ k (rowAt W j k) (input_shift ha ht k d),rowAt_input]
  rfl

theorem settles_shift (W : Spectrum s T) (hχ : Cutoff χ ρ) {G : EnergyIndex v T e → J}
    (hG : ∀ j, Settles
      (fun k => nearJet a M (lower a M ψ) w u χ k (rowAt W j k) (P.input k)) (G j))
    (d : ℕ) (i : EnergyIndex v T e) :
    Settles (fun k => nearJet a M (lower a M ψ) w u χ k (rowAt W i (k+d)) (P.input (k+d)))
      (∑ j, Φ (rowTransfer (a := a) (M := M) W e d i j) *
        (Φ (a.eval M (t⁻¹ ^ d)) * G j
          + RealJet.dot n (ψ (a.eval M (t⁻¹ ^ d))) * Φ (W.entry a M j (P.input 0)))) := by
  simp only [shifted hu ha ht W i hχ]
  exact Settles.sum fun j _ => (((hG j).linear (LinearMap.mulLeft ℝ _)).add
    (Settles.const _)).linear (LinearMap.mulLeft ℝ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis
end
