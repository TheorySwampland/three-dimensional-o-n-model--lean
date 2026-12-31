module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Slope

/-! The magnetic response transport at and away from resonance. -/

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

def motion (ψ : B →ₐ[ℝ] RealJet (n+1)) (t : R) (γ : J) (d : ℕ) : J :=
  γ + (Pair.jetRead a M (lower a M ψ) (a.eval M t))^d * RealJet.dot n (ψ (a.eval M (t⁻¹ ^ d)))

theorem transport {t : R} {P : Label s}
    (ha : Short.Advances a M (a.eval M t) P) (ht : constantCoeff t ≠ 0)
    (W : Spectrum s T) (i : EnergyIndex v T e) (γ : J) (d : ℕ) :
    ∑ j, Φ (rowTransfer (a := a) (M := M) W e d i j) *
        (Φ (a.eval M (t⁻¹ ^ d)) * (γ * Φ (W.entry a M j (P.input 0)))
          + RealJet.dot n (ψ (a.eval M (t⁻¹ ^ d))) * Φ (W.entry a M j (P.input 0))) =
      motion ψ t γ d * Φ (W.entry a M i (P.input 0)) := by
  let D₁ := RealJet.dot n (ψ (a.eval M (t⁻¹ ^ d)))
  have h₁ := congrArg Φ (row_shift ha W i d)
  simp only [map_sum,map_mul,map_pow] at h₁
  have h₂ : Φ (a.eval M (t⁻¹ ^ d)) * Φ (a.eval M t)^d = 1 := by
    rw [map_pow,map_pow,← mul_pow,← map_mul,← map_mul,MvPowerSeries.inv_mul_cancel t ht,
      map_one,map_one,one_pow]
  calc
    _ = (Φ (a.eval M (t⁻¹ ^ d)) * γ + D₁) *
        ∑ j, Φ (rowTransfer (a := a) (M := M) W e d i j) * Φ (W.entry a M j (P.input 0)) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by dsimp only [D₁]; ring
    _ = _ := by
      rw [h₁,← mul_assoc,add_mul,mul_right_comm _ γ,h₂,one_mul,mul_comm D₁]
      rfl

theorem motion_zero (ψ : B →ₐ[ℝ] RealJet (n+1)) (t : R) (γ : J) :
    motion ψ t γ 0 = γ := by
  have h := RealJet.dot_mul (n := n) 1 1
  have hp : RealJet.project n (1 : RealJet (n+1)) = 1 := map_one _
  rw [one_mul,hp,OneMemClass.coe_one,mul_one,one_mul] at h
  rw [motion,pow_zero,pow_zero,map_one,map_one,left_eq_add.mp h,mul_zero,add_zero]

open UniqueCFT.Rigidity.Ward (Order)

theorem band_growth {t : R} (ht : constantCoeff t = b^(-Δ))
    (W : Spectrum s T) (Γ x : EnergyIndex v T e → J) :
    ∃ k, Order (b^(Δ-e)) k (fun d => ∑ j, (∑ j',
       Φ (rowTransfer (a := a) (M := M) W e d j j') *
         (Φ (a.eval M (t⁻¹ ^ d)) * Γ j')) * x j) := by
  have hb := zero_lt_one.trans (Smooth.base_one v)
  have hr (y : R) : Jet.constant ℂ n (Φ (a.eval M y)) = ((constantCoeff y:ℝ):ℂ) := by
    change Jet.constant ℂ n (lower a M ψ (a.eval M y)).val = _
    rw [Letter.Period.constant_project a.experiment.zero,Pair.residue_eval]
  let f : R →+* J := (Φ).toRingHom.comp (a.eval M).toRingHom
  let A := f.mapMatrix (W.layer e).increment
  let D₀ : Matrix Unit Unit J := Matrix.of fun _ _ => f (C (b^(-Δ)) * t⁻¹ - 1)
  have hA (i j) : Jet.constant ℂ n (A i j) = 0 := by
    refine (hr _).trans ?_
    rw [(W.layer e).zero,Complex.ofReal_zero]
  have hD (i j) : Jet.constant ℂ n (D₀ i j) = 0 := by
    refine (hr _).trans ?_
    rw [map_sub,map_mul,constantCoeff_inv,constantCoeff_C,map_one,ht,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hb _).ne',sub_self,Complex.ofReal_zero]
  let θ : Matrix (EnergyIndex v T e) Unit J →ₗ[ℝ] J :=
    { toFun := fun Y => ∑ j, Y j () * x j
      map_add' := fun Y Z => by simp only [Matrix.add_apply,add_mul,sum_add_distrib]
      map_smul' := fun c Y => by
        simp only [Matrix.smul_apply,smul_mul_assoc,smul_sum,RingHom.id_apply] }
  obtain ⟨k,hk⟩ := transport_order (α := b^(-e)) (δ := b^Δ) hA hD θ (Matrix.of fun j _ => Γ j)
  refine ⟨k,?_⟩
  rw [show b^(Δ-e) = b^(-e)*b^Δ by rw [← Real.rpow_add hb]; congr 1; ring]
  convert hk using 2 with d
  have h₁ (j j') : Φ (rowTransfer (a := a) (M := M) W e d j j') =
      ((b^(-e) • (1+A))^d) j j' := by
    have hU : f.mapMatrix (W.layer e).unipotent = 1+A := by
      rw [Band.Frame.unipotent,map_add,map_one]
    have hp : (Φ).toRingHom.mapMatrix (((a.eval M).toRingHom.mapMatrix (W.layer e).unipotent)^d) =
        (1+A)^d := by
      rw [map_pow,← hU]
      rfl
    change Φ (((b^(-e))^d) • (((a.eval M).toRingHom.mapMatrix (W.layer e).unipotent)^d) j j') = _
    rw [map_smul,smul_pow,Matrix.smul_apply,← hp]
    rfl
  have h₂ : ((b^Δ • (1+D₀)) : Matrix Unit Unit J) () () = Φ (a.eval M t⁻¹) := by
    rw [Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply_eq,show D₀ () () = f (C (b^(-Δ)) * t⁻¹ - 1) from rfl,map_sub,
      map_one,add_sub_cancel]
    change b^Δ • Φ (a.eval M (C (b^(-Δ)) * t⁻¹)) = _
    rw [map_mul,show a.eval M (C (b^(-Δ))) = algebraMap ℝ B (b^(-Δ)) from (a.eval M).commutes _,
      ← Algebra.smul_def,map_smul,smul_smul,Real.rpow_neg hb.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hb _).ne',one_smul]
  have h₃ (l : ℕ) : ((b^Δ • (1+D₀))^l) () () = Φ (a.eval M (t⁻¹ ^ l)) := by
    induction l with
    | zero => rw [pow_zero,Matrix.one_apply_eq,pow_zero,map_one,map_one]
    | succ l ih =>
      rw [pow_succ,Matrix.mul_apply,Fintype.sum_unique,pow_succ t⁻¹ l,map_mul,map_mul]
      exact congrArg₂ (· * ·) ih h₂
  change _ = ∑ j, (((b^(-e) • (1+A))^d * Matrix.of (fun j _ => Γ j) * (b^Δ • (1+D₀))^d :
    Matrix (EnergyIndex v T e) Unit J) j ()) * x j
  refine sum_congr rfl fun j _ => congrArg (·*x j) ?_
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  refine sum_congr rfl fun j' _ => ?_
  rw [h₁,Matrix.mul_apply,Fintype.sum_unique]
  exact congrArg (_*·) ((mul_comm _ _).trans (congrArg (Γ j' * ·) (h₃ d).symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis
end
