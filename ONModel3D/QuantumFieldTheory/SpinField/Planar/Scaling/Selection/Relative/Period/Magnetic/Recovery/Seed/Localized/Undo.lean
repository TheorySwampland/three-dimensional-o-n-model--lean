module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Undo the common magnetic normalization in the presence of the distinguished central test. The powers of each leg and the correction at the central slot are exact identities. -/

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

open Letter.Period.Magnetic.Short (Scaled Advances)
open Product (indices groupedSeries)
variable {t : MvPowerSeries (Fin r) ℝ} {P : Fin q → Label s}

private theorem normalized {P : Label s} (h : Advances a M (a.eval M t) P) (d : ℕ) :
    Scaled a M ((a.eval M t)^d) (P.input 0) (P.input d) := by
  intro H
  induction d with
  | zero => rw [pow_zero,one_mul]
  | succ d ih =>
    have hs := h (d+1) H
    rw [P.advance_input] at hs
    rw [ih,hs,pow_succ,mul_assoc]


theorem undo (ht : constantCoeff t = b^(-Δ)) (hp : ∀ i, Advances a M (a.eval M t) (P i))
    (x : Cloud q) (z : Test) (d : ℕ) :
    mixed a M t x (batch P 0) z d =
      (b^3)^d • Product.joint a M (Fin.cons z (batch P d) : Fin (q+1) → Test)
        (sites (snap m d (origin x))) := by
  have ht₀ : constantCoeff t ≠ 0 := ht.trans_ne (Real.rpow_pos_of_pos (zero_lt_two.trans v.wide) _).ne'
  let J := Pair.raw s 0
  let L : Test →ₗ[R] R := LinearMap.flip J z
  have he := Scaled.group (s := s) (f := batch P 0) (g := batch P d)
    (fun i => normalized (hp i) d) (indices q) (sites (snap m d x)) L
  rw [show (indices q).length = q by simp [indices],← pow_mul,mul_comm d q,pow_mul] at he
  simp only [mixed,price,Short.snap_origin,Response.joint_raw,smul_pow,smul_mul_assoc]
  change (b^3)^d • (((a.eval M (t⁻¹))^q)^d *
    a.eval M (L (groupedSeries s (indices q) (batch P 0) (sites (snap m d x))))) = _
  rw [he,← mul_assoc,← mul_pow,← mul_pow,← map_mul,MvPowerSeries.inv_mul_cancel _ ht₀,
    map_one,one_pow,one_pow,one_mul]
  rfl

variable {ψ u}

theorem chosen_limit (ht : constantCoeff t = b^(-Δ)) (hp : ∀ i, Advances a M (a.eval M t) (P i))
    (ha : Available s) (hu : Moves a M w ψ u) (hd : Δ ≤ 3)
    {H : Fin r → Test} (hH : Chosen a M V w N H)
    (hP : ∀ i, V.Above a M Δ (batch P 0 i)) (hx : Function.Injective (origin x))
    (L : Dual ℝ (Jet ℂ n)) :
    Tendsto (fun d => ∑ j, weigh a M (lower a M ψ) L (u j)
      (mixed a M t x (batch P 0) (H j) d)) atTop
      (𝓝 (L (∑ j, u j * jetRead a M (lower a M ψ)
        (kernel a M (Fin.cons (Smooth.neutral p w j) P) (region (origin x)))))) := by
  have h₁ := selected_center w ha ht hd hH hx hP (fun j => weigh a M (lower a M ψ) L (u j))
  have h₂ := centered_limit w p ha hu P hx L
  have h := h₁.add h₂
  rw [zero_add] at h
  refine h.congr fun d => ?_
  simp only [undo ht hp,map_smul,smul_eq_mul,← mul_sum]
  rw [sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
