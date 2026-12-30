module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Transfer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Transfer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Limit

/-! The velocity of an arc is fixed by the transfer, and the output rows of the insertion
scale by one block. -/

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

open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (pairAt)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label neutral insertionScale insertionCorrection outputKernel)

local notation "β" => ((width m:ℝ)^(3:ℝ))

variable {a M} {T e : ℝ} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}

theorem velocity_block (hu : Moves a M w ψ u) (k : Fin r) :
    ∑ i, Pair.jetRead a M (lower a M ψ) (a.eval M ((1+w.increment) k i))*u i = u k := by
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro ℓ
  rw [map_sub,sub_eq_zero]
  have h := hu.balanced ℓ k 1
  have h₁ (c : Jet ℂ n) (x : B) : weigh a M (lower a M ψ) ℓ c x = ℓ (c*Pair.jetRead a M (lower a M ψ) x) := rfl
  simp only [h₁,mul_one,map_one] at h
  rw [map_sum,← h]
  exact sum_congr rfl fun i _ => congrArg ℓ (mul_comm _ _)

theorem velocity_correction (hu : Moves a M w ψ u) (k : Fin r) :
    ∑ i, Pair.jetRead a M (lower a M ψ) (a.eval M (insertionCorrection w k i))*u i = u k := by
  let Φ := stepMatrix (lower a M ψ) (insertionCorrection w)
  let U := stepMatrix (lower a M ψ) (1+w.increment)
  have h₂ : insertionCorrection w*(1+w.increment) = 1 := mul_eq_one_comm.mp (Smooth.insertion_mul w)
  have hK : Φ*U = 1 := by rw [← step_mul,h₂,step_one]
  have hU : U.mulVec u = u := funext fun k => velocity_block hu k
  have h₃ : Φ.mulVec u = u := by
    conv_lhs => rw [← hU]
    rw [Matrix.mulVec_mulVec,hK,Matrix.one_mulVec]
  exact congrFun h₃ k

theorem velocity_transfer (hu : Moves a M w ψ u) : transfer a M w (lower a M ψ) u = u := by
  rw [transfer_matrix]
  exact funext fun k => velocity_block hu k

/-- The generator does not move the velocity. -/
theorem velocity_rate (hu : Moves a M w ψ u) : rate a M w (lower a M ψ) u = 0 := by
  have h := UniqueCFT.Rigidity.Ward.generator_intertwine (E := ℝ) (U := 1)
    (V := transfer a M w (lower a M ψ)) (Real.log b) (n+1)
    (p := ContinuousLinearMap.toSpanSingleton ℝ u) (fun x => by
      rw [ContinuousLinearMap.toSpanSingleton_apply,ContinuousLinearMap.toSpanSingleton_apply,map_smul,
        velocity_transfer hu]
      rfl) 1
  have h₀ : UniqueCFT.Rigidity.Ward.generator (Real.log b) (n+1) (1 : ℝ →L[ℝ] ℝ) = 0 := by
    rw [UniqueCFT.Rigidity.Ward.generator,UniqueCFT.Rigidity.Ward.logStep,UniqueCFT.Rigidity.Ward.primitive,
      sub_self]
    simp only [zero_pow (Nat.succ_ne_zero _),smul_zero,sum_const_zero,neg_zero]
  rw [h₀,zero_apply,map_zero,ContinuousLinearMap.toSpanSingleton_apply,one_smul] at h
  exact h.symm

theorem legJet_scale (hu : Moves a M w ψ u) (h : Available s) (V : Spectrum s T)
    (i : Band.EnergyIndex v T e) (l : Fin r) {x : Vector} (hx : x ≠ 0) :
    legJet p w ψ u V i (neutral p w l) (b⁻¹ • x) = (β*(β*b^(-e))) • ∑ j, ∑ q,
      Pair.jetRead a M (lower a M ψ) (a.eval M (insertionCorrection w q l))*
        legJet p w ψ u V j (neutral p w q) x*
          Pair.jetRead a M (lower a M ψ) (a.eval M ((V.layer e).unipotent i j)) := by
  let Φ := Pair.jetRead a M (lower a M ψ)
  have hr (j : Band.EnergyIndex v T e) : Φ (rowTransfer (a := a) (M := M) V e 1 i j) =
      b^(-e) • Φ (a.eval M ((V.layer e).unipotent i j)) := by
    rw [rowTransfer,pow_one,pow_one,map_smul]
    rfl
  have hs (q l : Fin r) : Φ (a.eval M (insertionScale w 1 q l)) =
      β • Φ (a.eval M (insertionCorrection w q l)) := by
    rw [insertionScale,pow_one,pow_one,map_mul,show a.eval M (C β) = algebraMap ℝ _ β from
      (a.eval M).commutes _,← Algebra.smul_def,map_smul]
  have hv (q' : Fin r) : ∑ k, u k*Φ (a.eval M (insertionScale w 1 q' k)) = β • u q' := by
    simp only [hs,mul_smul_comm,← smul_sum]
    congr 1
    rw [← velocity_correction hu q']
    exact sum_congr rfl fun k _ => mul_comm _ _
  change ∑ k, u k*Φ (outputKernel a M V i ![neutral p w l,neutral p w k] (pairAt (b⁻¹ • x))) = _
  simp only [output_scale p w h V i l _ hx,map_sum,map_mul,mul_sum,hr]
  rw [sum_comm,smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm,smul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  have h₁ (q' : Fin r) : ∑ k, u k*(b^(-e) • Φ (a.eval M ((V.layer e).unipotent i j))*
      (Φ (a.eval M (insertionScale w 1 q l))*(Φ (a.eval M (insertionScale w 1 q' k))*
        Φ (outputKernel a M V j ![neutral p w q,neutral p w q'] (pairAt x))))) =
      (β*(β*b^(-e))) • (Φ (a.eval M (insertionCorrection w q l))*
        (u q'*Φ (outputKernel a M V j ![neutral p w q,neutral p w q'] (pairAt x)))*
          Φ (a.eval M ((V.layer e).unipotent i j))) := by
    have h₂ (k : Fin r) : u k*(b^(-e) • Φ (a.eval M ((V.layer e).unipotent i j))*
        (Φ (a.eval M (insertionScale w 1 q l))*(Φ (a.eval M (insertionScale w 1 q' k))*
          Φ (outputKernel a M V j ![neutral p w q,neutral p w q'] (pairAt x))))) =
        (u k*Φ (a.eval M (insertionScale w 1 q' k)))*((b^(-e) • Φ (a.eval M ((V.layer e).unipotent i j)))*
          (Φ (a.eval M (insertionScale w 1 q l))*
            Φ (outputKernel a M V j ![neutral p w q,neutral p w q'] (pairAt x)))) := by ring
    simp only [h₂]
    rw [← sum_mul,hv,hs]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
    congr 1 <;> ring
  simp only [h₁]
  rw [← smul_sum]
  congr 1
  change _ = _*(∑ q', _)*_
  rw [mul_sum,sum_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
