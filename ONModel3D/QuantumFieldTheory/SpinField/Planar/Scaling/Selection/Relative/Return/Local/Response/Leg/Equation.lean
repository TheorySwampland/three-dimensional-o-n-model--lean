module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Map
public import UniqueCFT.Analysis.Rigidity.Ward.Leg
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Transfer

/-! The leg equation: the connection of a column along an arc commutes with the logarithm
of the transfer up to the flux of the insertion through a shell. -/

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

open UniqueCFT.Rigidity.Arc (RealJet)

attribute [local instance] jetGroup jetSpace

open UniqueCFT.Rigidity.Ward (Flux flow logRadius)
open Smooth (insertionCorrection insertionScale)

local notation "β" => ((width m:ℝ)^(3:ℝ))

variable {a M} {n : ℕ} (w : Letter.Period.Neutral s) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))

private def dotMatrix (G : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin r) ℝ)) :
    Matrix (Fin r) (Fin r) (Jet ℂ n) := Matrix.of fun i j => RealJet.dot n (ψ (a.eval M (G i j)))

private theorem dot_matrix_mul (G H : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin r) ℝ)) :
    dotMatrix ψ (G*H) = dotMatrix ψ G*stepMatrix (lower a M ψ) H+stepMatrix (lower a M ψ) G*dotMatrix ψ H := by
  ext i j
  simp only [dotMatrix,stepMatrix,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply,map_sum,map_mul,
    RealJet.dot_mul,sum_add_distrib]
  rfl

private theorem dot_one : RealJet.dot n 1 = 0 := by
  have h := RealJet.dot_mul (n := n) 1 1
  have hp : RealJet.project n (1 : RealJet (n+1)) = 1 := map_one _
  rw [one_mul,hp,OneMemClass.coe_one,mul_one,one_mul] at h
  exact left_eq_add.mp h

private theorem dot_matrix_one : dotMatrix ψ (1 : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin r) ℝ)) = 0 := by
  ext i j
  rw [dotMatrix,Matrix.of_apply,Matrix.one_apply]
  split
  · rw [map_one,map_one,dot_one]; rfl
  · rw [map_zero,map_zero,map_zero]; rfl

private theorem slot_one (γ : Fin r → Fin r → Jet ℂ n) : Matrix.of (slotMatrix w ψ γ 1) =
    stepMatrix (lower a M ψ) (1+w.increment)*(Matrix.of γ*stepMatrix (lower a M ψ) (insertionCorrection w)+
      dotMatrix ψ (insertionCorrection w)) := by
  have hβ : β ≠ 0 := (Real.rpow_pos_of_pos (zero_lt_one.trans (Smooth.base_one v)) _).ne'
  have hc (t : ℝ) (f : MvPowerSeries (Fin r) ℝ) : a.eval M (C t*f) = t • a.eval M f := by
    rw [map_mul,show a.eval M (C t) = algebraMap ℝ _ t from (a.eval M).commutes t,← Algebra.smul_def]
  have hφ (t : ℝ) (f : MvPowerSeries (Fin r) ℝ) : (lower a M ψ (a.eval M (C t*f))).val =
      t • Pair.jetRead a M (lower a M ψ) (a.eval M f) := by
    rw [hc]
    exact map_smul (Pair.jetRead a M (lower a M ψ)) t _
  have hd (t : ℝ) (f : MvPowerSeries (Fin r) ℝ) : RealJet.dot n (ψ (a.eval M (C t*f))) =
      t • RealJet.dot n (ψ (a.eval M f)) := by
    rw [hc]
    let D : B →ₗ[ℝ] Jet ℂ n := (RealJet.dot n).comp ψ.toLinearMap
    exact D.map_smul t _
  ext i q
  simp only [Matrix.of_apply,slotMatrix,insertionUnscale,insertionScale,hφ,hd,pow_one,Matrix.mul_apply,
    Matrix.add_apply,stepMatrix,dotMatrix]
  refine sum_congr rfl fun l _ => ?_
  have h₁ : ∑ j, γ l j*(β • Pair.jetRead a M (lower a M ψ) (a.eval M (insertionCorrection w j q)))+
      β • RealJet.dot n (ψ (a.eval M (insertionCorrection w l q))) =
        β • (∑ j, γ l j*Pair.jetRead a M (lower a M ψ) (a.eval M (insertionCorrection w j q))+
          RealJet.dot n (ψ (a.eval M (insertionCorrection w l q)))) := by
    rw [smul_add,smul_sum]
    exact congrArg (·+_) (sum_congr rfl fun j _ => mul_smul_comm _ _ _)
  rw [h₁,smul_mul_smul_comm,inv_mul_cancel₀ hβ,one_smul]

private theorem slot_transfer (γ : Fin r → Fin r → Jet ℂ n) : Matrix.of (slotMatrix w ψ γ 1)*
    stepMatrix (lower a M ψ) (1+w.increment)+dotMatrix ψ (1+w.increment) =
      stepMatrix (lower a M ψ) (1+w.increment)*Matrix.of γ := by
  let U := stepMatrix (lower a M ψ) (1+w.increment)
  let K := stepMatrix (lower a M ψ) (insertionCorrection w)
  have h₁ : (1+w.increment)*insertionCorrection w = 1 := Smooth.insertion_mul w
  have h₂ : insertionCorrection w*(1+w.increment) = 1 := mul_eq_one_comm.mp h₁
  have hU : U*K = 1 := by rw [← step_mul,h₁,step_one]
  have hK : K*U = 1 := by rw [← step_mul,h₂,step_one]
  have hd : dotMatrix ψ (insertionCorrection w)*U+K*dotMatrix ψ (1+w.increment) = 0 := by
    rw [← dot_matrix_mul,h₂,dot_matrix_one]
  have h₃ : U*(dotMatrix ψ (insertionCorrection w)*U)+dotMatrix ψ (1+w.increment) = 0 := by
    have h₄ := congrArg (U*·) hd
    rwa [Matrix.mul_add,← Matrix.mul_assoc U K,hU,Matrix.one_mul,Matrix.mul_zero] at h₄
  rw [slot_one]
  change U*(Matrix.of γ*K+_)*U+_ = U*Matrix.of γ
  rw [Matrix.mul_assoc,Matrix.add_mul,Matrix.mul_assoc _ K,hK,Matrix.mul_one,Matrix.mul_add,add_assoc,h₃,
    add_zero]

private theorem dot_transfer (c : Fin r → Jet ℂ (n+1)) : columnDot r n (transfer a M w ψ c) =
    transfer a M w (lower a M ψ) (columnDot r n c)+(dotMatrix ψ (1+w.increment)).mulVec (columnProject r n c) := by
  rw [transfer_matrix,transfer_matrix]
  funext i
  change Jet.dot n (∑ j, _*c j) = ∑ j, _*Jet.dot n (c j)+∑ j, _*Jet.project n (c j)
  rw [map_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Jet.dot_mul,add_comm]
  rfl

/-- One block moves the connection by the flux through the shell of one block. -/
theorem slope_transfer (γ : Fin r → Fin r → Jet ℂ n) (c : Fin r → Jet ℂ (n+1)) :
    transfer a M w (lower a M ψ) (columnSlope r n γ c) = columnDot r n (transfer a M w ψ c)+
      columnMatrix (slotMatrix w ψ γ 1) (columnProject r n (transfer a M w ψ c)) := by
  have h₁ : columnSlope r n γ c = columnDot r n c+(Matrix.of γ).mulVec (columnProject r n c) := rfl
  have h₂ (x : Fin r → Jet ℂ n) : columnMatrix (slotMatrix w ψ γ 1) x =
      (Matrix.of (slotMatrix w ψ γ 1)).mulVec x := rfl
  rw [h₁,map_add,dot_transfer,transfer_project,h₂]
  refine Eq.trans ?_ (add_assoc (G := Fin r → Jet ℂ n) _ _ _).symm
  refine congrArg (transfer a M w (lower a M ψ) (columnDot r n c)+·) ?_
  rw [transfer_matrix,transfer_matrix,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← slot_transfer,
    Matrix.add_mulVec,add_comm]

variable {w ψ}

/-- The leg equation: the connection commutes with the generators up to the flux. -/
theorem leg_commutes {γ : Fin r → Fin r → Jet ℂ n} {J : ℝ → (Fin r → Jet ℂ n) →L[ℝ] (Fin r → Jet ℂ n)}
    {F : (Fin r → Jet ℂ n) →L[ℝ] (Fin r → Jet ℂ n)} (hJ : Flux (rate a M w (lower a M ψ)) J F)
    (h₁ : J (logRadius b⁻¹ 1) = columnMatrix fun j i => slotMatrix w ψ γ 1 j i-γ j i)
    (c : Fin r → Jet ℂ (n+1)) : columnSlope r n γ (rate a M w ψ c) =
      rate a M w (lower a M ψ) (columnSlope r n γ c)+F (columnProject r n c) := by
  have hl : logRadius b⁻¹ 1 = -Real.log b := by rw [logRadius,Nat.cast_one,one_mul,Real.log_inv]
  have hτ : logRadius b⁻¹ 1 ≠ 0 := by rw [hl]; exact neg_ne_zero.mpr (log_base v)
  have h := (UniqueCFT.Rigidity.Ward.leg_equation (δ := columnDot r n) (Γ := columnMatrix γ) hτ
    (rate_nilpotent w ψ) (rate_nilpotent w (lower a M ψ)) (rate_project w ψ) hJ fun x => ?_).1 c
  · have hp := rate_project w ψ c
    change columnDot r n (rate a M w ψ c)+columnMatrix γ (columnProject r n (rate a M w ψ c)) = _
    rw [hp]
    change _ = rate a M w (lower a M ψ) (columnDot r n c+columnMatrix γ (columnProject r n c))+_
    rw [map_add,← sub_eq_zero]
    rw [← sub_eq_zero] at h
    rw [← h]
    abel
  · let y := flow (rate a M w ψ) (logRadius b⁻¹ 1) x
    have hy : transfer a M w ψ y = x := by
      have h₃ := UniqueCFT.Rigidity.Ward.flow_apply (rate a M w ψ) (Real.log b) (logRadius b⁻¹ 1) x
      rw [hl,add_neg_cancel,UniqueCFT.Rigidity.Ward.flow_zero,flow_rate,← hl] at h₃
      exact h₃.symm
    rw [UniqueCFT.Rigidity.Ward.twist_apply,hl,neg_neg,flow_rate,← hl]
    change transfer a M w (lower a M ψ) (columnSlope r n γ y) = _
    rw [slope_transfer,hy,h₁]
    refine Eq.trans ?_ (add_assoc (G := Fin r → Jet ℂ n) _ _ _).symm
    refine congrArg (columnDot r n x+·) (funext fun i => ?_)
    rw [Pi.add_apply,columnMatrix_apply,columnMatrix_apply,columnMatrix_apply,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
