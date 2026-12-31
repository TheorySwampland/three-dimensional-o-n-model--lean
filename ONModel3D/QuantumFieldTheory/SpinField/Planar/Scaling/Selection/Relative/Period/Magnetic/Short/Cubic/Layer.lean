module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Component
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Origin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Each layer evolves by a matrix with scalar residue. The cubic block is the unique rate one component on every positive stride. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic

open Critical Reference Reference.Action Reference.Action.Series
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

variable {p q : ℕ} {T : ℝ}


open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open Letter.Period.Magnetic.Germ (WeakBound)
open Band (EnergyIndex levels)

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "γ" => ((width m:ℝ)^3)

open Matrix
variable (U : Spectrum s T) (e : ℝ)

def step : Matrix (EnergyIndex v T e) (EnergyIndex v T e) B :=
  1 + Matrix.of (fun i j => a.eval M ((U.layer e).increment i j))

theorem step_residue : (ρ).toRingHom.mapMatrix (step a M U e) = 1 := by
  rw [step,map_add,map_one,add_eq_left]
  ext i j
  exact (Pair.residue_eval a M _).trans ((U.layer e).zero i j)

variable {a M} (h : Available s) {P : Fin q → Label s} {t : QuotientRing (Fin r) a.drift M}
    (ha : ∀ i, Advances a M t (P i)) {x : Cloud q} (hx : Function.Injective x)
    (O : Fin p → Label s) (y : Cloud p)

include h ha hx

theorem evolve (n : ℕ) :
    (fun i => γ^(n+1) • coefficient a M U P t x (n+1) i) =
      ((γ*b^(-e)) • step a M U e) *ᵥ (fun i => γ^n • coefficient a M U P t x n i) := by
  rw [Matrix.smul_mulVec,step,Matrix.add_mulVec,one_mulVec]
  funext i
  exact weighted_step U h ha hx γ n i

theorem multiple (l : ℕ) :
    (fun i : EnergyIndex v T 3 => γ^l • coefficient a M U P t x l i) =
      (step a M U 3)^l *ᵥ (fun i => outputKernel a M U i P (region x)) := by
  have hb := one_pos.trans (Smooth.base_one v)
  have he : γ*b^(-(3:ℝ)) = 1 := by
    rw [Real.rpow_neg hb.le,Real.rpow_ofNat,mul_inv_cancel₀ (by positivity)]
  induction l with
  | zero => simp [initial]
  | succ l ih =>
    rw [evolve U 3 h ha hx,he,one_smul,ih,Matrix.mulVec_mulVec,pow_succ']

theorem layer (l : ℕ) :
    Pole.Term 1 (M+1) ((γ*b^(-e))^l) (fun n => γ^(l*n) • block a M U P O t e x y (l*n)) := by
  let L : (EnergyIndex v T e → B) →ₗ[ℝ] B :=
    ∑ i, (LinearMap.mulRight ℝ (kernel a M (outer U O e i) (region (origin y)))).comp
      (LinearMap.proj i)
  have h₀ : (ρ).toRingHom.mapMatrix ((γ*b^(-e)) • step a M U e) =
      (γ*b^(-e)) • (1 : Matrix (EnergyIndex v T e) (EnergyIndex v T e) ℝ) := by
    change Matrix.map _ ρ = _
    rw [Matrix.map_smul _ _ (map_smul ρ _)]
    exact congrArg ((γ*b^(-e)) • ·) (step_residue a M U e)
  have hh := Pole.subsequence (residue_nil a.drift M a.experiment.zero) h₀
    (y := fun n i => γ^n • coefficient a M U P t x n i) (evolve U e h ha hx) l
  simpa only [L,block,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    LinearMap.mulRight_apply,smul_mul_assoc,Finset.smul_sum] using hh.map L

omit h ha hx in
include v in
theorem rate {l : ℕ} (hl : 0 < l) (he : e ≠ 3) : (γ*b^(-e))^l ≠ 1 := by
  have hb := Smooth.base_one v
  have hb₀ := one_pos.trans hb
  intro hh
  have hr := (pow_eq_one_iff_of_nonneg (by positivity : 0 ≤ γ*b^(-e)) hl.ne').mp hh
  rw [Real.rpow_neg hb₀.le,← div_eq_mul_inv,div_eq_one_iff_eq (by positivity),
    ← Real.rpow_ofNat] at hr
  exact he ((Real.rpow_right_inj hb₀ hb.ne').mp hr.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic
end
