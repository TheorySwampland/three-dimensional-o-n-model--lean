module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Kernel.Drop

/-! At the scalar residue only the volume remains from the centered transfer, independently of the number of exterior marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Kernel

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates Neutral)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular)
open Band (Spectrum)
open Smooth (Label sites separated kernel batch)
open Product (indices groupedSeries joint)
open Letter.Period.Magnetic.Short (Scaled Cloud snap region origin snap_origin)
open Letter.Period.Magnetic.Short.Spin (Prepared label advances)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    (M : ℕ) (w : Neutral s) {q : ℕ} {α : ℝ} {V : Spectrum s 3}
    {p : Letter.Period.Magnetic.Short.Spin.Seed v} {t : MvPowerSeries (Fin r) ℝ}
    {x : Cloud q}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "b" => (width m:ℝ)
local notation "ρ" => residue a.drift M a.experiment.zero
local notation "u" => (b^(3:ℝ) * (b^Δ)^q)

set_option maxHeartbeats 1200000

theorem insertion (j : Fin r) (n : ℕ) (J : Test →ₗ[R] R) :
    ρ (a.eval M (J (Smooth.insertionInput w n j))) =
      (b^(3:ℝ))^n * ρ (a.eval M (J (w.centered j))) := by
  have hm : constantCoeff.mapMatrix (Smooth.insertionCorrection w ^ n) = 1 := by
    rw [map_pow,Smooth.insertion_correction_zero,one_pow]
  have hc (i : Fin r) : ρ (a.eval M (Smooth.insertionScale w n i j)) =
      (b^(3:ℝ))^n * if i = j then 1 else 0 := by
    rw [Pair.residue_eval,Smooth.insertionScale,map_mul,constantCoeff_C]
    congr 1
    exact (congrFun (congrFun hm i) j).trans Matrix.one_apply
  rw [Smooth.insertionInput,Smooth.insertion_apply,map_sum]
  simp only [map_mul,hc,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

theorem legs (h : Prepared a V p t α) (c : Fin q → Fin 2) (n : ℕ) (y : Fin q → Site)
    (J : Test →ₗ[R] R) :
    ρ (a.eval M (J (groupedSeries s (indices q) (batch (label V p ∘ c) n) y))) =
      ((b^Δ)^q)^n * ρ (a.eval M (J (groupedSeries s (indices q) (batch (label V p ∘ c) 0) y))) := by
  have hh := Scaled.group (s := s) (f := batch (label V p ∘ c) 0)
    (g := batch (label V p ∘ c) n) (fun i => Seed.advance_power M
      (advances a M V p h.available (h.lower.trans h.upper) (a.eval M t) (c i) (h.step M (c i))) n)
    (indices q) y J
  rw [show (indices q).length = q by simp [indices],← pow_mul,mul_comm n q,pow_mul] at hh
  have hb := zero_lt_one.trans (Smooth.base_one v)
  rw [hh,map_mul,map_pow,map_pow,show ρ (a.eval M t) = constantCoeff t from Pair.residue_eval a M t,h.base,Real.rpow_neg hb.le,
    inv_pow,inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _
      (Real.rpow_pos_of_pos hb _).ne')),one_mul]

theorem scale (h : Prepared a V p t α) (j : Fin r) (c : Fin q → Fin 2) (n : ℕ) (x : Cloud q) :
    ρ (joint a M (Fin.cons (Smooth.insertionInput w n j) (batch (label V p ∘ c) n) :
        Fin (q+1) → Test) (sites (snap m n (origin x)))) =
      u^n * ρ (joint a M (Fin.cons (w.centered j) (batch (label V p ∘ c) 0) :
        Fin (q+1) → Test) (sites (snap m n (origin x)))) := by
  rw [snap_origin,Response.joint_raw,Response.joint_raw,insertion,mul_pow,mul_assoc]
  exact congrArg ((b^(3:ℝ))^n * ·)
    (legs M h c n (sites (snap m n x)) ((Pair.raw s 0).flip (w.centered j)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Kernel
end
